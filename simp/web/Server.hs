{-# LANGUAGE OverloadedStrings #-}
-- Lab 3 Task 4: a web front end for the Simp compiler.
--
-- The browser sends Simp source code to this server.
-- The server runs the same pipeline as `simp -c`
--   (lex -> parse -> type inference -> pseudo assembly -> wasm)
-- and sends back the wasm binary, which the browser then runs with WebAssembly.instantiate.
--
-- Built on warp, a small Haskell web server. Run with `stack run simp-web`, then open http://localhost:3000
module Main where

import Control.Monad.State ( runState )
import qualified Data.ByteString.Lazy as BL
import qualified Data.Text.Lazy as TL
import qualified Data.Text.Lazy.Encoding as TLE
import Network.HTTP.Types ( status200, status400, status404, methodGet, methodPost )
import Network.Wai
import qualified Network.Wai.Handler.Warp as Warp

import qualified Lang.Simp.Syntax.Lexer as Lexer
import qualified Lang.Simp.Syntax.Parser as Parser
import Lang.Simp.Syntax.Parsec
    ( Parser(run),
      Result(Failed, Ok),
      Error,
      Progress(Empty, Consumed) )
import Lang.Simp.Syntax.AST ( Stmt )
import Lang.Simp.IR.MMUpDown ( Cogen(cogen) )
import Lang.Simp.IR.PseudoAssembly
import Lang.Simp.IR.Util ( StateInfo(StateInfo) )
import Lang.Simp.Semantics.TypeInf ( typeInf )
import Lang.Simp.Backend.Wasm ( convertMod )
import Language.Wasm ( encodeLazy )


-- the name of the exported wasm function, the page calls it with the user's input
funcName :: String
funcName = "main"


main :: IO ()
main = do
    putStrLn "Simp web front end running at http://localhost:3000"
    Warp.run 3000 app


-- every http request comes in here, we pick what to do based on the method and the path
app :: Application
app req respond =
    case (requestMethod req, pathInfo req) of
        -- 1. the page itself
        { (m, []) | m == methodGet ->
            respond (responseFile status200 [("Content-Type", "text/html; charset=utf-8"), ("Cache-Control", "no-store")] "web/index.html" Nothing)

        -- 2. simp source -> wasm binary
        ; (m, ["compile"]) | m == methodPost -> do
            src <- strictRequestBody req
            case compile (toString src) of
                { Left err -> respond (errorResponse err)
                ; Right pa ->
                    respond (responseLBS status200 [("Content-Type", "application/wasm")] (encodeLazy (convertMod funcName pa)))
                }

        -- 3. simp source -> pseudo assembly, so the user can see the IR
        ; (m, ["ir"]) | m == methodPost -> do
            src <- strictRequestBody req
            case compile (toString src) of
                { Left err -> respond (errorResponse err)
                ; Right pa ->
                    respond (responseLBS status200 [("Content-Type", "text/plain; charset=utf-8")] (fromString (unlines (map showLabeledInstr pa))))
                }

        -- anything else
        ; _ -> respond (responseLBS status404 [("Content-Type", "text/plain")] "not found")
        }


-- a compile error goes back to the browser as plain text with status 400
errorResponse :: String -> Response
errorResponse err = responseLBS status400 [("Content-Type", "text/plain; charset=utf-8")] (fromString err)

-- the request body is utf-8 bytes, the compiler wants a String
toString :: BL.ByteString -> String
toString bs = TL.unpack (TLE.decodeUtf8 bs)

fromString :: String -> BL.ByteString
fromString s = TLE.encodeUtf8 (TL.pack s)


-- the same steps as `simp -c` in app/Main.hs, but returning the pseudo assembly instead of writing a file
compile :: String -> Either Error [LabeledInstr]
compile src = do
    { toks  <- lexer src
    ; stmts <- parser toks
    ; _     <- typeInf stmts   -- reject ill-typed programs
    ; return (irGen stmts)
    }


-- copied from app/Main.hs
lexer :: String -> Either Error [Lexer.LToken]
lexer src =
    let lenv = Lexer.LEnv src 1 1
    in case run Lexer.lex lenv of
        { Consumed (Ok (toks, lenv))
            | Lexer.eof lenv    -> Right toks
            | otherwise         -> Left "lexing failed, the remaining token stream is not empty."
        ; Consumed (Failed err) -> Left err
        ; Empty (Ok (toks, lenv))
            | Lexer.eof lenv     -> Right toks
            | otherwise         -> Left "lexing failed, no token is consumed and the remaining token stream is not empty."
        ; Empty (Failed err)    -> Left err
        }

-- copied from app/Main.hs
parser :: [Lexer.LToken] -> Either Error [Stmt]
parser toks =
    let penv = Parser.PEnv toks
    in case run Parser.parser penv of
        { Consumed (Ok (stmts, penv))
            | Parser.done penv  -> Right stmts
            | otherwise         -> Left "parsing failed, the remaining token stream is not empty."
        ; Consumed (Failed err) -> Left err
        ; Empty (Ok (stmts, penv))
            | Parser.done penv  -> Right stmts
            | otherwise         -> Left "parsing failed, no token has been consumed."
        ; Empty (Failed err)    -> Left err
        }

-- copied from app/Main.hs
irGen :: [Stmt] -> [LabeledInstr]
irGen stmts =
    let st = StateInfo 1 "var" 1
    in case runState (cogen stmts) st of
        (instrs, st) -> instrs


-- print the pseudo assembly the way the lecture notes write it, e.g. "3: s <- c + s"
showLabeledInstr :: LabeledInstr -> String
showLabeledInstr (l, i) = show l ++ ": " ++ showInstr i

showInstr :: Instr -> String
showInstr (IMove d s)      = showOpr d ++ " <- " ++ showOpr s
showInstr (IPlus d s1 s2)  = showOpr d ++ " <- " ++ showOpr s1 ++ " + " ++ showOpr s2
showInstr (IMinus d s1 s2) = showOpr d ++ " <- " ++ showOpr s1 ++ " - " ++ showOpr s2
showInstr (IMult d s1 s2)  = showOpr d ++ " <- " ++ showOpr s1 ++ " * " ++ showOpr s2
showInstr (IDEqual d s1 s2) = showOpr d ++ " <- " ++ showOpr s1 ++ " == " ++ showOpr s2
showInstr (ILThan d s1 s2) = showOpr d ++ " <- " ++ showOpr s1 ++ " < " ++ showOpr s2
showInstr IRet             = "ret"
showInstr (IIfNot s l)     = "ifn " ++ showOpr s ++ " goto " ++ show l
showInstr (IGoto l)        = "goto " ++ show l

showOpr :: Opr -> String
showOpr (Regstr r)      = r
showOpr (IntLit c)      = show c
showOpr (Temp (AVar t)) = t
