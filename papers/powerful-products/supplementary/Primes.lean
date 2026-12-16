import Lucas
namespace E137Cert
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
theorem p2 : Nat.Prime 2 := by norm_num
theorem p3 : Nat.Prime 3 := by norm_num
theorem p5 : Nat.Prime 5 := by norm_num
theorem p7 : Nat.Prime 7 := by norm_num
theorem p11 : Nat.Prime 11 := by norm_num
theorem p13 : Nat.Prime 13 := by norm_num
theorem p17 : Nat.Prime 17 := by norm_num
theorem p19 : Nat.Prime 19 := by norm_num
theorem p23 : Nat.Prime 23 := by norm_num
theorem p29 : Nat.Prime 29 := by norm_num
theorem p31 : Nat.Prime 31 := by norm_num
theorem p37 : Nat.Prime 37 := by norm_num
theorem p41 : Nat.Prime 41 := by norm_num
theorem p47 : Nat.Prime 47 := by norm_num
theorem p71 : Nat.Prime 71 := by norm_num
theorem p73 : Nat.Prime 73 := by norm_num
theorem p79 : Nat.Prime 79 := by norm_num
theorem p89 : Nat.Prime 89 := by norm_num
theorem p97 : Nat.Prime 97 := by norm_num
theorem p103 : Nat.Prime 103 := by norm_num
theorem p109 : Nat.Prime 109 := by norm_num
theorem p127 : Nat.Prime 127 := by norm_num
theorem p131 : Nat.Prime 131 := by norm_num
theorem p151 : Nat.Prime 151 := by norm_num
theorem p179 : Nat.Prime 179 := by norm_num
theorem p181 : Nat.Prime 181 := by norm_num
theorem p211 : Nat.Prime 211 := by norm_num
theorem p227 : Nat.Prime 227 := by norm_num
theorem p239 : Nat.Prime 239 := by norm_num
theorem p241 : Nat.Prime 241 := by norm_num
theorem p263 : Nat.Prime 263 := by norm_num
theorem p283 : Nat.Prime 283 := by norm_num
theorem p311 : Nat.Prime 311 := by norm_num
theorem p313 : Nat.Prime 313 := by norm_num
theorem p317 : Nat.Prime 317 := by norm_num
theorem p373 : Nat.Prime 373 := by norm_num
theorem p383 : Nat.Prime 383 := by norm_num
theorem p409 : Nat.Prime 409 := by norm_num
theorem p443 : Nat.Prime 443 := by norm_num
theorem p457 : Nat.Prime 457 := by norm_num
theorem p467 : Nat.Prime 467 := by norm_num
theorem p521 : Nat.Prime 521 := by norm_num
theorem p599 : Nat.Prime 599 := by norm_num
theorem p647 : Nat.Prime 647 := by norm_num
theorem p659 : Nat.Prime 659 := by norm_num
theorem p757 : Nat.Prime 757 := by norm_num
theorem p853 : Nat.Prime 853 := by norm_num
theorem p953 : Nat.Prime 953 := by norm_num
theorem p1031 : Nat.Prime 1031 := by norm_num
theorem p1151 : Nat.Prime 1151 := by norm_num
theorem p1153 : Nat.Prime 1153 := by norm_num
theorem p1163 : Nat.Prime 1163 := by norm_num
theorem p1279 : Nat.Prime 1279 := by norm_num
theorem p1319 : Nat.Prime 1319 := by norm_num
theorem p1447 : Nat.Prime 1447 := by norm_num
theorem p1901 : Nat.Prime 1901 := by norm_num
theorem p2029 : Nat.Prime 2029 := by norm_num
theorem p2297 : Nat.Prime 2297 := by norm_num
theorem p2309 : Nat.Prime 2309 := by norm_num
theorem p2339 : Nat.Prime 2339 := by norm_num
theorem p2713 : Nat.Prime 2713 := by norm_num
theorem p3167 : Nat.Prime 3167 := by norm_num
theorem p4597 : Nat.Prime 4597 := by norm_num
theorem p5563 : Nat.Prime 5563 := by norm_num
theorem p6449 : Nat.Prime 6449 := by norm_num
theorem p8039 : Nat.Prime 8039 := by norm_num
theorem p8209 : Nat.Prime 8209 := by norm_num
theorem p8543 : Nat.Prime 8543 := by norm_num
theorem p8783 : Nat.Prime 8783 := by norm_num
theorem p9173 : Nat.Prime 9173 := by norm_num
theorem p9203 : Nat.Prime 9203 := by norm_num
theorem p12479 : Nat.Prime 12479 := by norm_num
theorem p22247 : Nat.Prime 22247 := by norm_num
theorem p23761 : Nat.Prime 23761 := by norm_num
theorem p28591 : Nat.Prime 28591 := by norm_num
theorem p32063 : Nat.Prime 32063 := by norm_num
theorem p37591 : Nat.Prime 37591 := by norm_num
theorem p42409 : Nat.Prime 42409 := by norm_num
theorem p43441 : Nat.Prime 43441 := by norm_num
theorem p61729 : Nat.Prime 61729 := by norm_num
theorem p75659 : Nat.Prime 75659 := by norm_num
theorem p111697 : Nat.Prime 111697 := by norm_num
theorem p144773 : Nat.Prime 144773 := by norm_num
theorem p156623 : Nat.Prime 156623 := by norm_num
theorem p160201 : Nat.Prime 160201 := by norm_num
theorem p226013 : Nat.Prime 226013 := by norm_num
theorem p274957 : Nat.Prime 274957 := by norm_num
theorem p371999 : Nat.Prime 371999 := by norm_num
theorem p424577 : Nat.Prime 424577 := by norm_num
theorem p453961 : Nat.Prime 453961 := by norm_num
theorem p530641 : Nat.Prime 530641 := by norm_num
theorem p752383 : Nat.Prime 752383 := by norm_num
theorem p774791 : Nat.Prime 774791 := by norm_num
theorem p796337 : Nat.Prime 796337 := by norm_num
theorem p977183 : Nat.Prime 977183 := by norm_num
theorem p1557641 : Nat.Prime 1557641 := by
  refine provePrime (a := 3) (n := 2^3 * (5^1 * (7^1 * (5563^1 * (1))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 1557641) (a := 3) (j := 3) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 1557641) (a := 3) (j := 1) p5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 1557641) (a := 3) (j := 1) p7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 1557641) (a := 3) (j := 1) p5563 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
theorem p1954367 : Nat.Prime 1954367 := by
  refine provePrime (a := 5) (n := 2^1 * (977183^1 * (1))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 1954367) (a := 5) (j := 1) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 1954367) (a := 5) (j := 1) p977183 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
theorem p1984079 : Nat.Prime 1984079 := by
  refine provePrime (a := 11) (n := 2^1 * (853^1 * (1163^1 * (1)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 1984079) (a := 11) (j := 1) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 1984079) (a := 11) (j := 1) p853 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 1984079) (a := 11) (j := 1) p1163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
theorem p1987849 : Nat.Prime 1987849 := by
  refine provePrime (a := 11) (n := 2^3 * (3^3 * (9203^1 * (1)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 1987849) (a := 11) (j := 3) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 1987849) (a := 11) (j := 3) p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 1987849) (a := 11) (j := 1) p9203 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
theorem p2192273 : Nat.Prime 2192273 := by
  refine provePrime (a := 3) (n := 2^4 * (181^1 * (757^1 * (1)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 2192273) (a := 3) (j := 4) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 2192273) (a := 3) (j := 1) p181 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 2192273) (a := 3) (j := 1) p757 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
theorem p6291487 : Nat.Prime 6291487 := by
  refine provePrime (a := 5) (n := 2^1 * (3^3 * (263^1 * (443^1 * (1))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 6291487) (a := 5) (j := 1) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 6291487) (a := 5) (j := 3) p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 6291487) (a := 5) (j := 1) p263 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 6291487) (a := 5) (j := 1) p443 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
theorem p28087249 : Nat.Prime 28087249 := by
  refine provePrime (a := 23) (n := 2^4 * (3^1 * (7^1 * (179^1 * (467^1 * (1)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 28087249) (a := 23) (j := 4) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 28087249) (a := 23) (j := 1) p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 28087249) (a := 23) (j := 1) p7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 28087249) (a := 23) (j := 1) p179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 28087249) (a := 23) (j := 1) p467 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
theorem p46558679 : Nat.Prime 46558679 := by
  refine provePrime (a := 13) (n := 2^1 * (103^1 * (226013^1 * (1)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 46558679) (a := 13) (j := 1) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 46558679) (a := 13) (j := 1) p103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 46558679) (a := 13) (j := 1) p226013 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
theorem p54007511 : Nat.Prime 54007511 := by
  refine provePrime (a := 17) (n := 2^1 * (5^1 * (2309^1 * (2339^1 * (1))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 54007511) (a := 17) (j := 1) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 54007511) (a := 17) (j := 1) p5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 54007511) (a := 17) (j := 1) p2309 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 54007511) (a := 17) (j := 1) p2339 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
theorem p72228769 : Nat.Prime 72228769 := by
  refine provePrime (a := 11) (n := 2^5 * (3^1 * (752383^1 * (1)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 72228769) (a := 11) (j := 5) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 72228769) (a := 11) (j := 1) p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 72228769) (a := 11) (j := 1) p752383 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
theorem p80259937 : Nat.Prime 80259937 := by
  refine provePrime (a := 5) (n := 2^5 * (3^1 * (29^1 * (127^1 * (227^1 * (1)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 80259937) (a := 5) (j := 5) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 80259937) (a := 5) (j := 1) p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 80259937) (a := 5) (j := 1) p29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 80259937) (a := 5) (j := 1) p127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 80259937) (a := 5) (j := 1) p227 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
theorem p88526929 : Nat.Prime 88526929 := by
  refine provePrime (a := 23) (n := 2^4 * (3^1 * (7^3 * (19^1 * (283^1 * (1)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 88526929) (a := 23) (j := 4) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 88526929) (a := 23) (j := 1) p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 88526929) (a := 23) (j := 3) p7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 88526929) (a := 23) (j := 1) p19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 88526929) (a := 23) (j := 1) p283 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
theorem p223611847 : Nat.Prime 223611847 := by
  refine provePrime (a := 3) (n := 2^1 * (3^1 * (17^1 * (2192273^1 * (1))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 223611847) (a := 3) (j := 1) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 223611847) (a := 3) (j := 1) p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 223611847) (a := 3) (j := 1) p17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 223611847) (a := 3) (j := 1) p2192273 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
theorem p1236940513 : Nat.Prime 1236940513 := by
  refine provePrime (a := 5) (n := 2^5 * (3^1 * (89^1 * (144773^1 * (1))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 1236940513) (a := 5) (j := 5) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 1236940513) (a := 5) (j := 1) p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 1236940513) (a := 5) (j := 1) p89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 1236940513) (a := 5) (j := 1) p144773 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
theorem p1384136641 : Nat.Prime 1384136641 := by
  refine provePrime (a := 11) (n := 2^6 * (3^3 * (5^1 * (160201^1 * (1))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 1384136641) (a := 11) (j := 6) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 1384136641) (a := 11) (j := 3) p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 1384136641) (a := 11) (j := 1) p5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 1384136641) (a := 11) (j := 1) p160201 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
theorem p22358088721 : Nat.Prime 22358088721 := by
  refine provePrime (a := 13) (n := 2^4 * (3^3 * (5^1 * (11^1 * (89^1 * (97^1 * (109^1 * (1)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 22358088721) (a := 13) (j := 4) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 22358088721) (a := 13) (j := 3) p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 22358088721) (a := 13) (j := 1) p5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 22358088721) (a := 13) (j := 1) p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 22358088721) (a := 13) (j := 1) p89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 22358088721) (a := 13) (j := 1) p97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 22358088721) (a := 13) (j := 1) p109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
theorem p34344797783 : Nat.Prime 34344797783 := by
  refine provePrime (a := 5) (n := 2^1 * (1031^1 * (2029^1 * (8209^1 * (1))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 34344797783) (a := 5) (j := 1) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 34344797783) (a := 5) (j := 1) p1031 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 34344797783) (a := 5) (j := 1) p2029 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 34344797783) (a := 5) (j := 1) p8209 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
theorem p68689595567 : Nat.Prime 68689595567 := by
  refine provePrime (a := 5) (n := 2^1 * (34344797783^1 * (1))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 68689595567) (a := 5) (j := 1) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 68689595567) (a := 5) (j := 1) p34344797783 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
theorem p99611141951 : Nat.Prime 99611141951 := by
  refine provePrime (a := 17) (n := 2^1 * (5^2 * (1279^1 * (1557641^1 * (1))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 99611141951) (a := 17) (j := 1) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 99611141951) (a := 17) (j := 2) p5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 99611141951) (a := 17) (j := 1) p1279 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 99611141951) (a := 17) (j := 1) p1557641 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
theorem p103136378329 : Nat.Prime 103136378329 := by
  refine provePrime (a := 7) (n := 2^3 * (3^3 * (17^1 * (28087249^1 * (1))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 103136378329) (a := 7) (j := 3) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 103136378329) (a := 7) (j := 3) p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 103136378329) (a := 7) (j := 1) p17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 103136378329) (a := 7) (j := 1) p28087249 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
theorem p6662713730399 : Nat.Prime 6662713730399 := by
  refine provePrime (a := 11) (n := 2^1 * (11^2 * (311^1 * (88526929^1 * (1))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 6662713730399) (a := 11) (j := 1) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 6662713730399) (a := 11) (j := 2) p11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 6662713730399) (a := 11) (j := 1) p311 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 6662713730399) (a := 11) (j := 1) p88526929 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
theorem p13325427460799 : Nat.Prime 13325427460799 := by
  refine provePrime (a := 11) (n := 2^1 * (6662713730399^1 * (1))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 13325427460799) (a := 11) (j := 1) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 13325427460799) (a := 11) (j := 1) p6662713730399 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
theorem p53719847633183 : Nat.Prime 53719847633183 := by
  refine provePrime (a := 5) (n := 2^1 * (17^1 * (796337^1 * (1984079^1 * (1))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 53719847633183) (a := 5) (j := 1) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 53719847633183) (a := 5) (j := 1) p17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 53719847633183) (a := 5) (j := 1) p796337 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 53719847633183) (a := 5) (j := 1) p1984079 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
theorem p125372284176421631 : Nat.Prime 125372284176421631 := by
  refine provePrime (a := 13) (n := 2^1 * (5^1 * (317^1 * (457^1 * (111697^1 * (774791^1 * (1))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 125372284176421631) (a := 13) (j := 1) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 125372284176421631) (a := 13) (j := 1) p5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 125372284176421631) (a := 13) (j := 1) p317 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 125372284176421631) (a := 13) (j := 1) p457 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 125372284176421631) (a := 13) (j := 1) p111697 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 125372284176421631) (a := 13) (j := 1) p774791 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
theorem p208241673295152023 : Nat.Prime 208241673295152023 := by
  refine provePrime (a := 5) (n := 2^1 * (37^1 * (373^1 * (647^1 * (42409^1 * (274957^1 * (1))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 208241673295152023) (a := 5) (j := 1) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 208241673295152023) (a := 5) (j := 1) p37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 208241673295152023) (a := 5) (j := 1) p373 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 208241673295152023) (a := 5) (j := 1) p647 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 208241673295152023) (a := 5) (j := 1) p42409 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 208241673295152023) (a := 5) (j := 1) p274957 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
theorem p250744568352843263 : Nat.Prime 250744568352843263 := by
  refine provePrime (a := 5) (n := 2^1 * (125372284176421631^1 * (1))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 250744568352843263) (a := 5) (j := 1) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 250744568352843263) (a := 5) (j := 1) p125372284176421631 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
theorem p501489136705686527 : Nat.Prime 501489136705686527 := by
  refine provePrime (a := 5) (n := 2^1 * (250744568352843263^1 * (1))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 501489136705686527) (a := 5) (j := 1) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 501489136705686527) (a := 5) (j := 1) p250744568352843263 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
theorem p201994208413931878801 : Nat.Prime 201994208413931878801 := by
  refine provePrime (a := 7) (n := 2^4 * (3^1 * (5^2 * (23^1 * (89^1 * (109^1 * (131^1 * (659^1 * (1901^1 * (4597^1 * (1))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 201994208413931878801) (a := 7) (j := 4) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 201994208413931878801) (a := 7) (j := 1) p3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 201994208413931878801) (a := 7) (j := 2) p5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 201994208413931878801) (a := 7) (j := 1) p23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 201994208413931878801) (a := 7) (j := 1) p89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 201994208413931878801) (a := 7) (j := 1) p109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 201994208413931878801) (a := 7) (j := 1) p131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 201994208413931878801) (a := 7) (j := 1) p659 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 201994208413931878801) (a := 7) (j := 1) p1901 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 201994208413931878801) (a := 7) (j := 1) p4597 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
theorem p370385962041286630031 : Nat.Prime 370385962041286630031 := by
  refine provePrime (a := 13) (n := 2^1 * (5^1 * (1447^1 * (9173^1 * (12479^1 * (223611847^1 * (1))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 370385962041286630031) (a := 13) (j := 1) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 370385962041286630031) (a := 13) (j := 1) p5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 370385962041286630031) (a := 13) (j := 1) p1447 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 370385962041286630031) (a := 13) (j := 1) p9173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 370385962041286630031) (a := 13) (j := 1) p12479 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 370385962041286630031) (a := 13) (j := 1) p223611847 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
theorem p1005965416935259005706408914025525247 : Nat.Prime 1005965416935259005706408914025525247 := by
  refine provePrime (a := 5) (n := 2^1 * (409^1 * (22247^1 * (371999^1 * (1987849^1 * (54007511^1 * (1384136641^1 * (1)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 1005965416935259005706408914025525247) (a := 5) (j := 1) p2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 1005965416935259005706408914025525247) (a := 5) (j := 1) p409 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 1005965416935259005706408914025525247) (a := 5) (j := 1) p22247 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 1005965416935259005706408914025525247) (a := 5) (j := 1) p371999 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 1005965416935259005706408914025525247) (a := 5) (j := 1) p1987849 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 1005965416935259005706408914025525247) (a := 5) (j := 1) p54007511 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine addFactor (m := 1005965416935259005706408914025525247) (a := 5) (j := 1) p1384136641 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  exact doneFactors _ _
end E137Cert
