The aim of the project is to apply the techniques and concepts taught in this module to develop a simple compiler for the SIMP language. 


## Lab 3 Task 4: Web Front End

A web page where you type a Simp program, compile it to WebAssembly, and run it in the browser.

### How to run

```
cd simp
stack run simp-web
```

Then open http://localhost:3000

### How it works

1. The page sends the Simp code to the server.
2. The server compiles it (lex, parse, type check, pseudo assembly, wasm) and sends back the wasm.
3. The browser runs the wasm with the `input` value and shows the result.

The page also shows the pseudo assembly, and shows an error message if the program does not compile.

### Files

- `simp/web/Server.hs`: the server
- `simp/web/index.html`: the web page
