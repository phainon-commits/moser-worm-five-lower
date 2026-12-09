import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0251
def c9771 : Cut := ⟨9771,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8610882487532389,-8476337448664696),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f9771 : AnnotatedLeaf := [⟨⟨26967656097844529,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨26393715992238146,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨18696221947845259,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.rotate 2 .terminal)⟩]
def t9771 : CornerProof.Search := .done
def c9772 : Cut := ⟨9772,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8476337448664696,-8341792409797002),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f9772 : AnnotatedLeaf := [⟨⟨26967656097844529,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨26393715992238146,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨18696221947845259,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.rotate 2 .terminal)⟩]
def t9772 : CornerProof.Search := .done
def c9773 : Cut := ⟨9773,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-14278408165199213,-13598483966856393),(-8341792409797002,-8207247370929309),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f9773 : AnnotatedLeaf := [⟨⟨26967656097844529,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨26393715992238146,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨18696221947845259,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.rotate 2 .terminal)⟩]
def t9773 : CornerProof.Search := .done
def c9776 : Cut := ⟨9776,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f9776 : AnnotatedLeaf := [⟨⟨26967656097844529,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26393715992238146,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18696221947845259,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9776 : CornerProof.Search := .done
def c9778 : Cut := ⟨9778,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f9778 : AnnotatedLeaf := [⟨⟨9624447559631238,[6, 2, 7, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨574609376539807,[6, 2, 7, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨61858537101756890,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t9778 : CornerProof.Search := .done
def c9780 : Cut := ⟨9780,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-8476337448664696),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f9780 : AnnotatedLeaf := [⟨⟨26967656097844529,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨26393715992238146,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨18696221947845259,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.rotate 2 .terminal)⟩]
def t9780 : CornerProof.Search := .done
def c9781 : Cut := ⟨9781,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8476337448664696,-8341792409797002),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f9781 : AnnotatedLeaf := [⟨⟨26967656097844529,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨26393715992238146,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨18696221947845259,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.rotate 2 .terminal)⟩]
def t9781 : CornerProof.Search := .done
def c9782 : Cut := ⟨9782,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-14278408165199213,-13598483966856393),(-8341792409797002,-8207247370929309),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f9782 : AnnotatedLeaf := [⟨⟨26967656097844529,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨26393715992238146,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨18696221947845259,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.rotate 2 .terminal)⟩]
def t9782 : CornerProof.Search := .done
def c9786 : Cut := ⟨9786,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f9786 : AnnotatedLeaf := [⟨⟨26967656097844529,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26393715992238146,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18696221947845259,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9786 : CornerProof.Search := .done
def c9800 : Cut := ⟨9800,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f9800 : AnnotatedLeaf := [⟨⟨66788730223853282,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨57448060961926,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5211415753112727,[0, 9, 6, 2, 7, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9800 : CornerProof.Search := .done
def c9808 : Cut := ⟨9808,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f9808 : AnnotatedLeaf := [⟨⟨5541457908492916,[0, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨18678837476822857,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨47837298652612161,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t9808 : CornerProof.Search := .done
def c9810 : Cut := ⟨9810,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f9810 : AnnotatedLeaf := [⟨⟨5508079755578717,[0, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨19789911121136524,[2, 7, 10, 1, 11, 3, 4, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨46759603161212693,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t9810 : CornerProof.Search := .done
def c9816 : Cut := ⟨9816,[(66026219018932111,68384298269608258),(342216251254375798,343100530973379353),(0,3537118876014220),(-11558711371827934,-10878787173485114),(-6727251943384680,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f9816 : AnnotatedLeaf := [⟨⟨31609061694472108,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11466753578001354,[0, 6, 2, 10, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨28981778765454472,[0, 6, 2, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t9816 : CornerProof.Search := .done
def c9823 : Cut := ⟨9823,[(66026219018932111,68384298269608258),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-6727251943384680,-6458161865649292),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f9823 : AnnotatedLeaf := [⟨⟨4993222908407684,[2, 7, 10, 1, 11, 4, 12, 0, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨4051497600239985,[6, 2, 10, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨63012873529280266,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t9823 : CornerProof.Search := .done
def c9846 : Cut := ⟨9846,[(70742377520284405,73100456770960552),(343100530973379353,343984810692382908),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-5439393586742557),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f9846 : AnnotatedLeaf := [⟨⟨11850350450480007,[0, 6, 2, 7, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨15653644226904469,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨44553599360543459,[0, 6, 2, 7, 1, 5]⟩,(.rotate 5 .terminal)⟩]
def t9846 : CornerProof.Search := .done
def c9849 : Cut := ⟨9849,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-7534522176590841,-7265432098855454),(-14958332363542032,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9849 : AnnotatedLeaf := [⟨⟨14282994432901341,[0, 9, 6, 2, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22226895040599258,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35547704564427336,[6, 2, 7, 1, 3, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t9849 : CornerProof.Search := .done
def c9872 : Cut := ⟨9872,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-7534522176590841,-6996342021120067),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9872 : AnnotatedLeaf := [⟨⟨19460767936509641,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨24875901244549102,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27720924856869192,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t9872 : CornerProof.Search := .done
def c9873 : Cut := ⟨9873,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-7534522176590841,-6996342021120067),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f9873 : AnnotatedLeaf := [⟨⟨19460767936509641,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨24875901244549102,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27720924856869192,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t9873 : CornerProof.Search := .done
def cuts : List Cut := [c9771,c9772,c9773,c9776,c9778,c9780,c9781,c9782,c9786,c9800,c9808,c9810,c9816,c9823,c9846,c9849,c9872,c9873]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9771,t9771,c9771.box),(f9772,t9772,c9772.box),(f9773,t9773,c9773.box),(f9776,t9776,c9776.box),(f9778,t9778,c9778.box),(f9780,t9780,c9780.box),(f9781,t9781,c9781.box),(f9782,t9782,c9782.box),(f9786,t9786,c9786.box),(f9800,t9800,c9800.box),(f9808,t9808,c9808.box),(f9810,t9810,c9810.box),(f9816,t9816,c9816.box),(f9823,t9823,c9823.box),(f9846,t9846,c9846.box),(f9849,t9849,c9849.box),(f9872,t9872,c9872.box),(f9873,t9873,c9873.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9771 : FifthStrict.CornerKernel.rawCheck f9771 t9771 c9771.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9771 : StrictCut c9771 := physical c9771 f9771 t9771 check9771
theorem check9772 : FifthStrict.CornerKernel.rawCheck f9772 t9772 c9772.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9772 : StrictCut c9772 := physical c9772 f9772 t9772 check9772
theorem check9773 : FifthStrict.CornerKernel.rawCheck f9773 t9773 c9773.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9773 : StrictCut c9773 := physical c9773 f9773 t9773 check9773
theorem check9776 : FifthStrict.CornerKernel.rawCheck f9776 t9776 c9776.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9776 : StrictCut c9776 := physical c9776 f9776 t9776 check9776
theorem check9778 : FifthStrict.CornerKernel.rawCheck f9778 t9778 c9778.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9778 : StrictCut c9778 := physical c9778 f9778 t9778 check9778
theorem check9780 : FifthStrict.CornerKernel.rawCheck f9780 t9780 c9780.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9780 : StrictCut c9780 := physical c9780 f9780 t9780 check9780
theorem check9781 : FifthStrict.CornerKernel.rawCheck f9781 t9781 c9781.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9781 : StrictCut c9781 := physical c9781 f9781 t9781 check9781
theorem check9782 : FifthStrict.CornerKernel.rawCheck f9782 t9782 c9782.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9782 : StrictCut c9782 := physical c9782 f9782 t9782 check9782
theorem check9786 : FifthStrict.CornerKernel.rawCheck f9786 t9786 c9786.box = true := check_of_batch batchCheckOK 8 rfl
theorem area9786 : StrictCut c9786 := physical c9786 f9786 t9786 check9786
theorem check9800 : FifthStrict.CornerKernel.rawCheck f9800 t9800 c9800.box = true := check_of_batch batchCheckOK 9 rfl
theorem area9800 : StrictCut c9800 := physical c9800 f9800 t9800 check9800
theorem check9808 : FifthStrict.CornerKernel.rawCheck f9808 t9808 c9808.box = true := check_of_batch batchCheckOK 10 rfl
theorem area9808 : StrictCut c9808 := physical c9808 f9808 t9808 check9808
theorem check9810 : FifthStrict.CornerKernel.rawCheck f9810 t9810 c9810.box = true := check_of_batch batchCheckOK 11 rfl
theorem area9810 : StrictCut c9810 := physical c9810 f9810 t9810 check9810
theorem check9816 : FifthStrict.CornerKernel.rawCheck f9816 t9816 c9816.box = true := check_of_batch batchCheckOK 12 rfl
theorem area9816 : StrictCut c9816 := physical c9816 f9816 t9816 check9816
theorem check9823 : FifthStrict.CornerKernel.rawCheck f9823 t9823 c9823.box = true := check_of_batch batchCheckOK 13 rfl
theorem area9823 : StrictCut c9823 := physical c9823 f9823 t9823 check9823
theorem check9846 : FifthStrict.CornerKernel.rawCheck f9846 t9846 c9846.box = true := check_of_batch batchCheckOK 14 rfl
theorem area9846 : StrictCut c9846 := physical c9846 f9846 t9846 check9846
theorem check9849 : FifthStrict.CornerKernel.rawCheck f9849 t9849 c9849.box = true := check_of_batch batchCheckOK 15 rfl
theorem area9849 : StrictCut c9849 := physical c9849 f9849 t9849 check9849
theorem check9872 : FifthStrict.CornerKernel.rawCheck f9872 t9872 c9872.box = true := check_of_batch batchCheckOK 16 rfl
theorem area9872 : StrictCut c9872 := physical c9872 f9872 t9872 check9872
theorem check9873 : FifthStrict.CornerKernel.rawCheck f9873 t9873 c9873.box = true := check_of_batch batchCheckOK 17 rfl
theorem area9873 : StrictCut c9873 := physical c9873 f9873 t9873 check9873
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9771
  · exact area9772
  · exact area9773
  · exact area9776
  · exact area9778
  · exact area9780
  · exact area9781
  · exact area9782
  · exact area9786
  · exact area9800
  · exact area9808
  · exact area9810
  · exact area9816
  · exact area9823
  · exact area9846
  · exact area9849
  · exact area9872
  · exact area9873
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0251
