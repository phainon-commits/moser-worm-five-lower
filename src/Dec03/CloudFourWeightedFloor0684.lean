import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0684
def c29984 : Cut := ⟨29984,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-2719696793371279,-2039772595028460),(-2690900777353873,-1076360310941549)]⟩
def f29984 : AnnotatedLeaf := [⟨⟨7166350240922322,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨2765574278228158,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18413153345384860,[0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12044655554243130,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨31667860619149463,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t29984 : CornerProof.Search := .done
theorem check29984 : FifthStrict.CornerKernel.rawCheck f29984 t29984 c29984.box = true := by decide +kernel
theorem area29984 : StrictCut c29984 := physical c29984 f29984 t29984 check29984
def c29985 : Cut := ⟨29985,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12578597669342164),(-8610882487532389,-8072702332061615),(-13598483966856393,-12918559768513574),(-10225422953944712,-9687242798473938),(-2719696793371279,-2039772595028460),(-3229080932824647,-1076360310941549)]⟩
def f29985 : AnnotatedLeaf := [⟨⟨2077835127567150,[2, 7, 1, 11, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18416195544947548,[2, 7, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12850871801021299,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18171730789686652,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20540960774705284,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29985 : CornerProof.Search := .done
theorem check29985 : FifthStrict.CornerKernel.rawCheck f29985 t29985 c29985.box = true := by decide +kernel
theorem area29985 : StrictCut c29985 := physical c29985 f29985 t29985 check29985
def c29988 : Cut := ⟨29988,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f29988 : AnnotatedLeaf := [⟨⟨13639978476498320,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18747167963866767,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15740263219545581,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10305598844757328,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨13624585533259938,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t29988 : CornerProof.Search := .done
theorem check29988 : FifthStrict.CornerKernel.rawCheck f29988 t29988 c29988.box = true := by decide +kernel
theorem area29988 : StrictCut c29988 := physical c29988 f29988 t29988 check29988
def c30001 : Cut := ⟨30001,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-11558711371827934),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f30001 : AnnotatedLeaf := [⟨⟨4886282742385436,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨945654681773835,[0, 9, 6, 2, 1, 11, 3, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8577702712244198,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨44002693229449934,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13645260672074531,[2, 7, 10, 1, 3, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t30001 : CornerProof.Search := .done
theorem check30001 : FifthStrict.CornerKernel.rawCheck f30001 t30001 c30001.box = true := by decide +kernel
theorem area30001 : StrictCut c30001 := physical c30001 f30001 t30001 check30001
def c30002 : Cut := ⟨30002,[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f30002 : AnnotatedLeaf := [⟨⟨28812993579195821,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20558578063814023,[0, 9, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨2936403738429665,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4791177666123382,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14958440990365042,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,.terminal⟩]
def t30002 : CornerProof.Search := .done
theorem check30002 : FifthStrict.CornerKernel.rawCheck f30002 t30002 c30002.box = true := by decide +kernel
theorem area30002 : StrictCut c30002 := physical c30002 f30002 t30002 check30002
def c30006 : Cut := ⟨30006,[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,10611356628042660),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]⟩
def f30006 : AnnotatedLeaf := [⟨⟨586307638701488,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13667135470481740,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨41852452497720553,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3502186996448548,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12449511434575605,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t30006 : CornerProof.Search := .done
theorem check30006 : FifthStrict.CornerKernel.rawCheck f30006 t30006 c30006.box = true := by decide +kernel
theorem area30006 : StrictCut c30006 := physical c30006 f30006 t30006 check30006
def c30009 : Cut := ⟨30009,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f30009 : AnnotatedLeaf := [⟨⟨4886282742385436,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨945654681773835,[0, 9, 6, 2, 1, 11, 3, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8577702712244198,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨44002693229449934,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13645260672074531,[2, 7, 10, 1, 3, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t30009 : CornerProof.Search := .done
theorem check30009 : FifthStrict.CornerKernel.rawCheck f30009 t30009 c30009.box = true := by decide +kernel
theorem area30009 : StrictCut c30009 := physical c30009 f30009 t30009 check30009
def c30010 : Cut := ⟨30010,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f30010 : AnnotatedLeaf := [⟨⟨4886282742385436,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨945654681773835,[0, 9, 6, 2, 1, 11, 3, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8577702712244198,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨44002693229449934,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13645260672074531,[2, 7, 10, 1, 3, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t30010 : CornerProof.Search := .done
theorem check30010 : FifthStrict.CornerKernel.rawCheck f30010 t30010 c30010.box = true := by decide +kernel
theorem area30010 : StrictCut c30010 := physical c30010 f30010 t30010 check30010
def c30017 : Cut := ⟨30017,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,14148475504056880),(-15638256561884852,-14958332363542032),(-9149062643003164,-8610882487532389),(-14958332363542032,-14278408165199213),(-11301783264886261,-10763603109415486),(-4079545190056918,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f30017 : AnnotatedLeaf := [⟨⟨39010950700309066,[6, 2, 7, 10, 1, 11, 3, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4824053006654464,[0, 9, 6, 2, 7, 1, 8, 12, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8344840590139993,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10946706067551878,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8931043673272533,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 1 3 true (.side 2 true) .terminal (.cut 0 3 true (.side 10 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal)))⟩]
def t30017 : CornerProof.Search := .done
theorem check30017 : FifthStrict.CornerKernel.rawCheck f30017 t30017 c30017.box = true := by decide +kernel
theorem area30017 : StrictCut c30017 := physical c30017 f30017 t30017 check30017
def c30032 : Cut := ⟨30032,[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8072702332061615,-7534522176590841),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-56432625346743)]⟩
def f30032 : AnnotatedLeaf := [⟨⟨30414124631760844,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3284852934149249,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1017980905576682,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31684472344533403,[0, 9, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5656163221907756,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t30032 : CornerProof.Search := .done
theorem check30032 : FifthStrict.CornerKernel.rawCheck f30032 t30032 c30032.box = true := by decide +kernel
theorem area30032 : StrictCut c30032 := physical c30032 f30032 t30032 check30032
def c30048 : Cut := ⟨30048,[(71921417145622478,72510936958291515),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-10878787173485114,-10538825074313705),(-9149062643003164,-8610882487532389),(-12238635570170754,-11898673470999344),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f30048 : AnnotatedLeaf := [⟨⟨10373863399102693,[2, 1, 11, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2115379007558356,[6, 2, 10, 1, 11, 12, 0]⟩,.terminal⟩,⟨⟨4885270040072544,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨13988397408028408,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨40694684183165932,[0, 9, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t30048 : CornerProof.Search := .done
theorem check30048 : FifthStrict.CornerKernel.rawCheck f30048 t30048 c30048.box = true := by decide +kernel
theorem area30048 : StrictCut c30048 := physical c30048 f30048 t30048 check30048
def c30056 : Cut := ⟨30056,[(72510936958291515,73100456770960552),(347079789708895350,347521929568397128),(3537118876014220,7074237752028440),(-10878787173485114,-10538825074313705),(-9149062643003164,-8610882487532389),(-12238635570170754,-11898673470999344),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f30056 : AnnotatedLeaf := [⟨⟨10373863399102693,[2, 1, 11, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2115379007558356,[6, 2, 10, 1, 11, 12, 0]⟩,.terminal⟩,⟨⟨4885270040072544,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨13988397408028408,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨40694684183165932,[0, 9, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t30056 : CornerProof.Search := .done
theorem check30056 : FifthStrict.CornerKernel.rawCheck f30056 t30056 c30056.box = true := by decide +kernel
theorem area30056 : StrictCut c30056 := physical c30056 f30056 t30056 check30056
def c30057 : Cut := ⟨30057,[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11218749272656524,-10878787173485114),(-10225422953944712,-9687242798473938),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f30057 : AnnotatedLeaf := [⟨⟨2376523726744745,[0, 9, 6, 2, 1, 11, 3, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25353774958417653,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6187198866929670,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28709510659591636,[0, 9, 6, 2, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9430585826244229,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t30057 : CornerProof.Search := .done
theorem check30057 : FifthStrict.CornerKernel.rawCheck f30057 t30057 c30057.box = true := by decide +kernel
theorem area30057 : StrictCut c30057 := physical c30057 f30057 t30057 check30057
def c30063 : Cut := ⟨30063,[(74279496396298625,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-12918559768513574,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-3229080932824647,-1076360310941549)]⟩
def f30063 : AnnotatedLeaf := [⟨⟨15556619813897284,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16179036737327859,[0, 9, 6, 2, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨74946527023150,[0, 6, 2, 1, 11, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨21974252447016745,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18272738512662896,[0, 9, 6, 2, 1, 3, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t30063 : CornerProof.Search := .done
theorem check30063 : FifthStrict.CornerKernel.rawCheck f30063 t30063 c30063.box = true := by decide +kernel
theorem area30063 : StrictCut c30063 := physical c30063 f30063 t30063 check30063
def c30118 : Cut := ⟨30118,[(71921417145622478,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-2039772595028460),(-8610882487532389,-8072702332061615),(-6119317785085377,-5439393586742557),(-10225422953944712,-9687242798473938),(-1359848396685640,-679924198342820),(-2152720621883098,-1076360310941549)]⟩
def f30118 : AnnotatedLeaf := [⟨⟨6983031607423941,[0, 6, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨19813467861945648,[0, 9, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9426557076735012,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19466102628960542,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16368434862862790,[6, 2, 7, 10, 1, 11, 5, 12, 0]⟩,.terminal⟩]
def t30118 : CornerProof.Search := .done
theorem check30118 : FifthStrict.CornerKernel.rawCheck f30118 t30118 c30118.box = true := by decide +kernel
theorem area30118 : StrictCut c30118 := physical c30118 f30118 t30118 check30118
def c30147 : Cut := ⟨30147,[(61310060517579817,66026219018932111),(346637649849393573,367860363105478894),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-16123120853166999,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f30147 : AnnotatedLeaf := [⟨⟨7191214434321049,[0, 2, 7, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨644151151739494,[2, 7, 10, 1, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30258758947412658,[0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12915234076361540,[0, 6, 2, 10, 1, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21048235428093191,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t30147 : CornerProof.Search := .done
theorem check30147 : FifthStrict.CornerKernel.rawCheck f30147 t30147 c30147.box = true := by decide +kernel
theorem area30147 : StrictCut c30147 := physical c30147 f30147 t30147 check30147
def c30178 : Cut := ⟨30178,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(1019886297514229,1359848396685639),(-8610882487532389,-5381801554707744),(-3739583090885509,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-3229080932824647,-1076360310941549)]⟩
def f30178 : AnnotatedLeaf := [⟨⟨24458984292068965,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2589065598752551,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20134198394549755,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9582098663096801,[0, 9, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15293247089459862,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t30178 : CornerProof.Search := .done
theorem check30178 : FifthStrict.CornerKernel.rawCheck f30178 t30178 c30178.box = true := by decide +kernel
theorem area30178 : StrictCut c30178 := physical c30178 f30178 t30178 check30178
def c30183 : Cut := ⟨30183,[(66026219018932111,75458536021636699),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-7534522176590841,-6996342021120067),(0,679924198342819),(-2152720621883098,0)]⟩
def f30183 : AnnotatedLeaf := [⟨⟨3590722937263852,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨23142733225763266,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15214924375850712,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15253112594847805,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14856100904202299,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30183 : CornerProof.Search := .done
theorem check30183 : FifthStrict.CornerKernel.rawCheck f30183 t30183 c30183.box = true := by decide +kernel
theorem area30183 : StrictCut c30183 := physical c30183 f30183 t30183 check30183
def cuts : List Cut := [c29984,c29985,c29988,c30001,c30002,c30006,c30009,c30010,c30017,c30032,c30048,c30056,c30057,c30063,c30118,c30147,c30178,c30183]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29984
  · exact area29985
  · exact area29988
  · exact area30001
  · exact area30002
  · exact area30006
  · exact area30009
  · exact area30010
  · exact area30017
  · exact area30032
  · exact area30048
  · exact area30056
  · exact area30057
  · exact area30063
  · exact area30118
  · exact area30147
  · exact area30178
  · exact area30183
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0684
