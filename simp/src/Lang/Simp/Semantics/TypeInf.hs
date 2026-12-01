{-# LANGUAGE FlexibleInstances #-}
module Lang.Simp.Semantics.TypeInf where 

import qualified Data.Map as DM
import qualified Data.Set as DS 
import Control.Monad

import Lang.Simp.Syntax.AST  

-- | simple type
data Type = IntTy | BoolTy 
    deriving (Show, Eq, Ord)

-- | extended type 
data ExType = MonoType Type | TypeVar String 
    deriving (Show, Eq, Ord)

type TypeEnv = DM.Map Var Type 


-- | type constraints
type TypeConstrs = DS.Set (ExType, ExType)



-- | extract type variables type from constaints
getTVars :: TypeConstrs -> DS.Set String 
getTVars tcs = 
    DS.unions (map go (DS.toList tcs)) 
    where 
        go :: (ExType, ExType) -> DS.Set String
        go (TypeVar n1, TypeVar n2) = DS.fromList [n1,n2] 
        go (TypeVar n1, _)          = DS.singleton n1
        go (_, TypeVar n2)          = DS.singleton n2  
        go (_, _)                   = DS.empty


-- | type substitution 
data TypeSubst = Empty -- ^ [] 
    | RevComp (String, ExType) TypeSubst -- ^ psi compose [type/a]
    deriving (Show, Eq)


-- | make a singleton type substitution 
singleton :: String -> ExType -> TypeSubst 
singleton name ty = RevComp (name,ty) Empty 


-- | composition of two type substitutions
-- | 
compose :: TypeSubst -> TypeSubst -> TypeSubst 
compose ts1 Empty = ts1 
compose ts1 (RevComp s ts2) = RevComp s (compose ts1 ts2) 



class Substitutable a where 
    applySubst :: TypeSubst -> a -> a 

-- | apply type subst to an extended type
-- Lab 2 Task 2.1
instance Substitutable ExType where
    applySubst Empty a = a
    applySubst (RevComp (s, eT) rest) t = 
        case t of
            TypeVar v 
                | v == s -> applySubst rest eT
            other -> applySubst rest other

-- Lab 2 Task 2.1 end

instance (Substitutable a, Substitutable b) => Substitutable (a,b) where
    applySubst psi (a,b) = (applySubst psi a, applySubst psi b) 


instance (Substitutable a) => Substitutable [a] where 
    applySubst psi as = map (applySubst psi) as 


-- | type inference type class 
class Infer a where 
    infer :: a -> TypeConstrs 


instance (Infer a) => Infer [a] where 
    infer as = foldl (\acc a -> DS.union acc (infer a)) DS.empty as 


instance Infer Stmt where 
    infer Nop               = DS.empty 
    infer (Assign x e)      = 
        let n = varname x
            alphax = TypeVar n 
        in case inferExp e of 
            (exTy, k) -> DS.insert (alphax, exTy) k
    infer (Ret x)           = DS.empty 
    -- Lab 2 Task 2.3
    infer (While cond b) = case inferExp cond of
        (eT, tC) ->
            let bC = infer b
                loopC = DS.singleton (eT, MonoType BoolTy)
            in loopC `DS.union` tC `DS.union` bC
    infer (If cond th el) = case inferExp cond of
        (eT, tC) ->
            let thC = infer th
                elC = infer el
                condC = DS.singleton (eT, MonoType BoolTy)
            in tC `DS.union` thC `DS.union` condC `DS.union` elC
    -- Lab 2 Task 2.3 end 



inferExp :: Exp -> (ExType, TypeConstrs)
inferExp (ConstExp (IntConst v))    = (MonoType IntTy, DS.empty)
inferExp (ConstExp (BoolConst v))   = (MonoType BoolTy, DS.empty)
inferExp (VarExp v) = 
    let n = varname v
    in (TypeVar n, DS.empty)
inferExp (ParenExp e)               = inferExp e
-- Lab 2 Task 2.3
inferExp (Minus e1 e2)              = 
    case (inferExp e1, inferExp e2) of 
        ((exty1, k1), (exty2, k2)) -> 
            let k = DS.fromList [(exty1, MonoType IntTy), (exty2, MonoType IntTy)] `DS.union` k1 `DS.union` k2
            in (MonoType IntTy, k)
inferExp (Plus e1 e2)               = 
    case (inferExp e1, inferExp e2) of 
        ((exty1, k1), (exty2, k2)) -> 
            let k = DS.fromList [(exty1, MonoType IntTy), (exty2, MonoType IntTy)] `DS.union` k1 `DS.union` k2
            in (MonoType IntTy, k)
inferExp (Mult e1 e2)               = 
    case (inferExp e1, inferExp e2) of 
        ((exty1, k1), (exty2, k2)) -> 
            let k = DS.fromList [(exty1, MonoType IntTy), (exty2, MonoType IntTy)] `DS.union` k1 `DS.union` k2
            in (MonoType IntTy, k)
inferExp (DEqual e1 e2)              = 
    case (inferExp e1, inferExp e2) of 
        ((exty1, k1), (exty2, k2)) -> 
            let k = DS.fromList [(exty1, exty2)] `DS.union` k1 `DS.union` k2
            in (MonoType BoolTy, k)
inferExp (LThan e1 e2)              = 
    case (inferExp e1, inferExp e2) of 
        ((exty1, k1), (exty2, k2)) -> 
            let k = DS.fromList [(exty1, exty2)] `DS.union` k1 `DS.union` k2
            in (MonoType BoolTy, k)
-- Lab 2 Task 2.3 end 


-- | Unification type class 
class Unifiable a where
    mgu :: a -> Either String TypeSubst


-- | unify two extypes 
-- Lab 2 Task 2.2 
instance Unifiable (ExType,ExType) where
    mgu (eT1, eT2)
        | eT1 == eT2 = Right Empty
    mgu (TypeVar name, ty) = Right (singleton name ty)
    mgu (ty, TypeVar name) = Right (singleton name ty)
    mgu (exTy1, exTy2) = Left ("error: unable to unify " ++ show exTy1 ++ " with " ++ show exTy2)
    


-- | unifying a list of unifaibles
instance (Unifiable a, Substitutable a) => Unifiable [a] where
    mgu []      = Right Empty 
    mgu (x:xs)  = case mgu x of
        Left err -> Left err
        Right s1 -> case mgu (applySubst s1 xs) of
            Left err -> Left err
            Right s2 -> Right (compose s2 s1)
-- Lab 2 Task 2.2 end


-- | unifying a set of type constraints (i.e. a set of (ExType, ExType))
instance Unifiable TypeConstrs where 
    mgu tyconstrs = mgu (DS.toList tyconstrs)



-- | grounding a type variable's name given a type substitution 
ground :: String -> TypeSubst -> Either String Type
ground name subst = case applySubst subst (TypeVar name) of 
    MonoType t -> Right t 
    _          -> Left $ "error: type inference failed. " ++ name ++ "'s type cannot be grounded with " ++ show subst


typeInf :: [Stmt] -> Either String TypeEnv 
typeInf s = let typeConstraints = infer s
            in case mgu typeConstraints of 
                Left err    -> Left err
                Right subst -> 
                    let varnames = DS.toList (getTVars typeConstraints)
                        agg :: TypeEnv -> String -> Either String TypeEnv 
                        agg acc varname = do 
                            ty <- ground varname subst
                            return (DM.insert (Var varname) ty acc)
                    in foldM agg DM.empty varnames