# META
~~~ini
description=An access with nothing after its dot keeps its receiver in brackets that do not close
type=snippet
~~~
# SOURCE
~~~roc
f = |a, _| a

x = {
    p = { name: "Ada" }
    f(1, [p., missing.
}
~~~
# EXPECTED
EXPECTED RECORD ACCESSOR - unclosed_access_keeps_receiver.md:5:12:5:13
EXPECTED RECORD ACCESSOR - unclosed_access_keeps_receiver.md:5:22:5:23
EXPECTED LIST SEPARATOR - unclosed_access_keeps_receiver.md:6:1:6:2
UNEXPECTED EXPRESSION SYNTAX - unclosed_access_keeps_receiver.md:6:1:6:2
EXPECTED LIST SEPARATOR - unclosed_access_keeps_receiver.md:7:1:7:1
EXPECTED CALL ARGUMENT END - unclosed_access_keeps_receiver.md:7:1:7:1
EXPECTED CLOSING BRACE - unclosed_access_keeps_receiver.md:7:1:7:1
NAME NOT IN SCOPE - unclosed_access_keeps_receiver.md:5:15:5:22
# PROBLEMS
~~~clojure
(reports
	(report
		(severity runtime_error)
		(title "Expected Record Accessor")
		(region (start 5 12) (end 5 13))
		(headline
			(reflow "I was parsing access after `.`, and I expected a field name or tuple index."))
		(document
			(reflow "Required record access uses ")
			(annotated code ".name")
			(reflow ", optional record access uses ")
			(annotated code ".?name")
			(reflow ", and tuple access uses ")
			(annotated code ".0")
			(reflow ". Accessor names must be lowercase and adjacent to their punctuation.")
			(line-break)
			(line-break)
			(text "For example:")
			(line-break)
			(line-break)
			(annotation-start code-block)
			(indent 1)
			(text "person.name")
			(line-break)
			(indent 1)
			(text "maybe_person.?name")
			(line-break)
			(indent 1)
			(text "pair.0")
			(annotation-end)
			(line-break)
			(line-break)
			(source-region (file "unclosed_access_keeps_receiver.md") (start 5 12) (end 5 13) (annotation error) (line-text "    f(1, [p., missing."))))
	(report
		(severity runtime_error)
		(title "Expected Record Accessor")
		(region (start 5 22) (end 5 23))
		(headline
			(reflow "I was parsing access after `.`, and I expected a field name or tuple index."))
		(document
			(reflow "Required record access uses ")
			(annotated code ".name")
			(reflow ", optional record access uses ")
			(annotated code ".?name")
			(reflow ", and tuple access uses ")
			(annotated code ".0")
			(reflow ". Accessor names must be lowercase and adjacent to their punctuation.")
			(line-break)
			(line-break)
			(text "For example:")
			(line-break)
			(line-break)
			(annotation-start code-block)
			(indent 1)
			(text "person.name")
			(line-break)
			(indent 1)
			(text "maybe_person.?name")
			(line-break)
			(indent 1)
			(text "pair.0")
			(annotation-end)
			(line-break)
			(line-break)
			(source-region (file "unclosed_access_keeps_receiver.md") (start 5 22) (end 5 23) (annotation error) (line-text "    f(1, [p., missing."))))
	(report
		(severity runtime_error)
		(title "Expected List Separator")
		(region (start 6 1) (end 6 2))
		(headline
			(reflow "I was parsing a list expression, and I expected `,` or `]`."))
		(document
			(reflow "Separate list elements with commas and close the list with ")
			(annotated code "]")
			(reflow ".")
			(line-break)
			(line-break)
			(text "For example:")
			(line-break)
			(line-break)
			(annotation-start code-block)
			(indent 1)
			(text "[1, 2, 3]")
			(annotation-end)
			(line-break)
			(line-break)
			(annotated code "}")
			(reflow " closes the current construct, so the parser was looking for the missing item before it.")
			(line-break)
			(line-break)
			(source-region (file "unclosed_access_keeps_receiver.md") (start 6 1) (end 6 2) (annotation error) (line-text "}"))))
	(report
		(severity runtime_error)
		(title "Unexpected Expression Syntax")
		(region (start 6 1) (end 6 2))
		(headline
			(reflow "I was parsing an expression, and this token cannot start an expression here."))
		(document
			(reflow "Expressions can be names, literals, tags, records, lists, tuples, lambdas, blocks, conditionals, matches, or function calls.")
			(line-break)
			(line-break)
			(text "For example:")
			(line-break)
			(line-break)
			(annotation-start code-block)
			(indent 1)
			(text "add(1, 2)")
			(annotation-end)
			(line-break)
			(line-break)
			(annotated code "}")
			(reflow " closes the current construct, so the parser was looking for the missing item before it.")
			(line-break)
			(line-break)
			(source-region (file "unclosed_access_keeps_receiver.md") (start 6 1) (end 6 2) (annotation error) (line-text "}"))))
	(report
		(severity runtime_error)
		(title "Expected List Separator")
		(region (start 7 1) (end 7 1))
		(headline
			(reflow "I was parsing a list expression, and I expected `,` or `]`."))
		(document
			(reflow "Separate list elements with commas and close the list with ")
			(annotated code "]")
			(reflow ".")
			(line-break)
			(line-break)
			(text "For example:")
			(line-break)
			(line-break)
			(annotation-start code-block)
			(indent 1)
			(text "[1, 2, 3]")
			(annotation-end)
			(line-break)
			(line-break)
			(reflow "I reached the end of the file before this construct was complete.")
			(line-break)
			(line-break)
			(source-region (file "unclosed_access_keeps_receiver.md") (start 7 1) (end 7 1) (annotation error) (line-text ""))))
	(report
		(severity runtime_error)
		(title "Expected Call Argument End")
		(region (start 7 1) (end 7 1))
		(headline
			(reflow "I was parsing function or method call arguments, and I expected `,` or `)`."))
		(document
			(reflow "Function call arguments go inside parentheses and are separated with commas.")
			(line-break)
			(line-break)
			(text "For example:")
			(line-break)
			(line-break)
			(annotation-start code-block)
			(indent 1)
			(text "add(1, 2)")
			(annotation-end)
			(line-break)
			(line-break)
			(reflow "I reached the end of the file before this construct was complete.")
			(line-break)
			(line-break)
			(source-region (file "unclosed_access_keeps_receiver.md") (start 7 1) (end 7 1) (annotation error) (line-text ""))))
	(report
		(severity runtime_error)
		(title "Expected Closing Brace")
		(region (start 7 1) (end 7 1))
		(headline
			(reflow "I was parsing a block expression, and I expected `}` before the file ended."))
		(document
			(reflow "Close the block after its final statement or expression.")
			(line-break)
			(line-break)
			(text "For example:")
			(line-break)
			(line-break)
			(annotation-start code-block)
			(indent 1)
			(text "{")
			(line-break)
			(indent 1)
			(text "    answer = 42")
			(line-break)
			(indent 1)
			(text "    answer")
			(line-break)
			(indent 1)
			(text "}")
			(annotation-end)
			(line-break)
			(line-break)
			(reflow "I reached the end of the file before this construct was complete.")
			(line-break)
			(line-break)
			(source-region (file "unclosed_access_keeps_receiver.md") (start 7 1) (end 7 1) (annotation error) (line-text ""))))
	(report
		(severity runtime_error)
		(title "Name Not In Scope")
		(region (start 5 15) (end 5 22))
		(headline
			(reflow "Nothing is named ")
			(annotated symbol-unqualified "missing")
			(reflow " in this scope."))
		(document
			(reflow "Is it misspelled, or is there an import missing?")
			(line-break)
			(line-break)
			(source-region (file "unclosed_access_keeps_receiver.md") (start 5 15) (end 5 22) (annotation error) (line-text "    f(1, [p., missing.")))))
~~~
# TOKENS
~~~zig
LowerIdent,OpAssign,OpBar,LowerIdent,Comma,Underscore,OpBar,LowerIdent,
LowerIdent,OpAssign,OpenCurly,
LowerIdent,OpAssign,OpenCurly,LowerIdent,OpColon,StringStart,StringPart,StringEnd,CloseCurly,
LowerIdent,NoSpaceOpenRound,Int,Comma,OpenSquare,LowerIdent,Dot,Comma,LowerIdent,Dot,
CloseCurly,
EndOfFile,
~~~
# PARSE
~~~clojure
(file
	(type-mod)
	(statements
		(s-decl
			(p-ident (raw "f"))
			(e-lambda
				(args
					(p-ident (raw "a"))
					(p-underscore))
				(e-ident (raw "a"))))
		(s-decl
			(p-ident (raw "x"))
			(e-block
				(statements
					(s-decl
						(p-ident (raw "p"))
						(e-record
							(field (field "name")
								(e-string
									(e-string-part (raw "Ada"))))))
					(e-unclosed (reason "expected_expr_apply_close_round")
						(e-unclosed (reason "expected_expr_close_square_or_comma")
							(e-incomplete-access
								(e-ident (raw "p")))
							(e-incomplete-access
								(e-ident (raw "missing"))))))))))
~~~
# FORMATTED
~~~roc
f = |a, _| a

x = {
	p = { name: "Ada" }
}
~~~
# CANONICALIZE
~~~clojure
(can-ir
	(d-let
		(p-assign (ident "f"))
		(e-lambda
			(args
				(p-assign (ident "a"))
				(p-underscore))
			(e-lookup-local
				(p-assign (ident "a")))))
	(d-let
		(p-assign (ident "x"))
		(e-block
			(s-let
				(p-assign (ident "p"))
				(e-record
					(fields
						(field (name "name")
							(e-string
								(e-literal (string "Ada")))))))
			(e-runtime-error (tag "expr_syntax_error")
				(e-runtime-error (tag "expr_syntax_error")
					(e-runtime-error (tag "expr_syntax_error")
						(e-lookup-local
							(p-assign (ident "p")))))))))
~~~
# TYPES
~~~clojure
(inferred-types
	(defs
		(patt (type "b, _arg -> b"))
		(patt (type "_b")))
	(expressions
		(expr (type "b, _arg -> b"))
		(expr (type "_b"))))
~~~
