import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0419
def c4476 : Cut := ⟨4476,[(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8072702332061615,-7803612254326228),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-513596986688794)]⟩
def f4476 : AnnotatedLeaf := [⟨⟨15494435927239022,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨816177128290001,[2, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25735902360381090,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨30011078622017820,[2, 7, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t4476 : CornerProof.Search := .done
theorem check4476 : FifthStrict.CornerKernel.rawCheck f4476 t4476 c4476.box = true := by decide +kernel
theorem area4476 : StrictCut c4476 := physical c4476 f4476 t4476 check4476
def c4477 : Cut := ⟨4477,[(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8072702332061615,-7803612254326228),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-528613789286298)]⟩
def f4477 : AnnotatedLeaf := [⟨⟨15494435927239022,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨816177128290001,[2, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25735902360381090,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨30011078622017820,[2, 7, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t4477 : CornerProof.Search := .done
theorem check4477 : FifthStrict.CornerKernel.rawCheck f4477 t4477 c4477.box = true := by decide +kernel
theorem area4477 : StrictCut c4477 := physical c4477 f4477 t4477 check4477
def c4493 : Cut := ⟨4493,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9102367160338764),(-2719696793371279,-1359848396685640),(-2152720621883098,-555758605536326)]⟩
def f4493 : AnnotatedLeaf := [⟨⟨6620439163681967,[0, 6, 2, 10, 1, 11, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨44822347984575947,[6, 2, 7, 10, 1, 11, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨5552568607480244,[0, 6, 2, 10, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨15062238282189776,[0, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t4493 : CornerProof.Search := .done
theorem check4493 : FifthStrict.CornerKernel.rawCheck f4493 t4493 c4493.box = true := by decide +kernel
theorem area4493 : StrictCut c4493 := physical c4493 f4493 t4493 check4493
def c4496 : Cut := ⟨4496,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f4496 : AnnotatedLeaf := [⟨⟨15952793490280748,[6, 2, 7, 1, 11, 3, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨264264596835449,[6, 2, 7, 1, 11, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨516857592819011,[6, 2, 7, 1, 12, 0, 9]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨55323678357992727,[2, 7, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t4496 : CornerProof.Search := .done
theorem check4496 : FifthStrict.CornerKernel.rawCheck f4496 t4496 c4496.box = true := by decide +kernel
theorem area4496 : StrictCut c4496 := physical c4496 f4496 t4496 check4496
def c4498 : Cut := ⟨4498,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f4498 : AnnotatedLeaf := [⟨⟨1976367012326227,[0, 9, 6, 2, 7, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16872377966631166,[2, 7, 1, 11, 3, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7680979460326689,[2, 7, 10, 1, 12, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨45527869598643851,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12, 4]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩]
def t4498 : CornerProof.Search := .done
theorem check4498 : FifthStrict.CornerKernel.rawCheck f4498 t4498 c4498.box = true := by decide +kernel
theorem area4498 : StrictCut c4498 := physical c4498 f4498 t4498 check4498
def c4499 : Cut := ⟨4499,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f4499 : AnnotatedLeaf := [⟨⟨17280168248773437,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10851039606311997,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17615425789030162,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26310960393812338,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4499 : CornerProof.Search := .done
theorem check4499 : FifthStrict.CornerKernel.rawCheck f4499 t4499 c4499.box = true := by decide +kernel
theorem area4499 : StrictCut c4499 := physical c4499 f4499 t4499 check4499
def c4500 : Cut := ⟨4500,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f4500 : AnnotatedLeaf := [⟨⟨17280168248773437,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10851039606311997,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17615425789030162,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26310960393812338,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4500 : CornerProof.Search := .done
theorem check4500 : FifthStrict.CornerKernel.rawCheck f4500 t4500 c4500.box = true := by decide +kernel
theorem area4500 : StrictCut c4500 := physical c4500 f4500 t4500 check4500
def c4529 : Cut := ⟨4529,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f4529 : AnnotatedLeaf := [⟨⟨2882549117624816,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨24325953363395993,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨10336248037978202,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34512843518928923,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t4529 : CornerProof.Search := .done
theorem check4529 : FifthStrict.CornerKernel.rawCheck f4529 t4529 c4529.box = true := by decide +kernel
theorem area4529 : StrictCut c4529 := physical c4529 f4529 t4529 check4529
def c4531 : Cut := ⟨4531,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f4531 : AnnotatedLeaf := [⟨⟨16890535183310189,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨3962051215686064,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨275950753597283,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨50929056885334399,[0, 6, 2, 10, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩]
def t4531 : CornerProof.Search := .done
theorem check4531 : FifthStrict.CornerKernel.rawCheck f4531 t4531 c4531.box = true := by decide +kernel
theorem area4531 : StrictCut c4531 := physical c4531 f4531 t4531 check4531
def c4552 : Cut := ⟨4552,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-9518938776799475,-8839014578456656),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f4552 : AnnotatedLeaf := [⟨⟨16890535183310189,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3962051215686064,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨275950753597283,[0, 6, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨50929056885334399,[0, 6, 2, 10, 1, 11, 4]⟩,.terminal⟩]
def t4552 : CornerProof.Search := .done
theorem check4552 : FifthStrict.CornerKernel.rawCheck f4552 t4552 c4552.box = true := by decide +kernel
theorem area4552 : StrictCut c4552 := physical c4552 f4552 t4552 check4552
def c4558 : Cut := ⟨4558,[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9552697759606245,-9418152720738551),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f4558 : AnnotatedLeaf := [⟨⟨10555634300555701,[6, 2, 10, 1, 8, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3668358365541067,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15857042854919991,[6, 2, 7, 10, 1, 8, 4, 0, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨41976558516911175,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 4]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t4558 : CornerProof.Search := .done
theorem check4558 : FifthStrict.CornerKernel.rawCheck f4558 t4558 c4558.box = true := by decide +kernel
theorem area4558 : StrictCut c4558 := physical c4558 f4558 t4558 check4558
def c4574 : Cut := ⟨4574,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f4574 : AnnotatedLeaf := [⟨⟨2989997006340938,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5045894703806400,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨5271180249550190,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨58750522078230406,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t4574 : CornerProof.Search := .done
theorem check4574 : FifthStrict.CornerKernel.rawCheck f4574 t4574 c4574.box = true := by decide +kernel
theorem area4574 : StrictCut c4574 := physical c4574 f4574 t4574 check4574
def c4575 : Cut := ⟨4575,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f4575 : AnnotatedLeaf := [⟨⟨2989997006340938,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5045894703806400,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨5271180249550190,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨58750522078230406,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t4575 : CornerProof.Search := .done
theorem check4575 : FifthStrict.CornerKernel.rawCheck f4575 t4575 c4575.box = true := by decide +kernel
theorem area4575 : StrictCut c4575 := physical c4575 f4575 t4575 check4575
def c4576 : Cut := ⟨4576,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f4576 : AnnotatedLeaf := [⟨⟨2989997006340938,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5045894703806400,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨5271180249550190,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨58750522078230406,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t4576 : CornerProof.Search := .done
theorem check4576 : FifthStrict.CornerKernel.rawCheck f4576 t4576 c4576.box = true := by decide +kernel
theorem area4576 : StrictCut c4576 := physical c4576 f4576 t4576 check4576
def c4587 : Cut := ⟨4587,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f4587 : AnnotatedLeaf := [⟨⟨2989997006340938,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5045894703806400,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨5271180249550190,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨58750522078230406,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t4587 : CornerProof.Search := .done
theorem check4587 : FifthStrict.CornerKernel.rawCheck f4587 t4587 c4587.box = true := by decide +kernel
theorem area4587 : StrictCut c4587 := physical c4587 f4587 t4587 check4587
def c4588 : Cut := ⟨4588,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f4588 : AnnotatedLeaf := [⟨⟨2989997006340938,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5045894703806400,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨5271180249550190,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨58750522078230406,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t4588 : CornerProof.Search := .done
theorem check4588 : FifthStrict.CornerKernel.rawCheck f4588 t4588 c4588.box = true := by decide +kernel
theorem area4588 : StrictCut c4588 := physical c4588 f4588 t4588 check4588
def c4592 : Cut := ⟨4592,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f4592 : AnnotatedLeaf := [⟨⟨2989997006340938,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5045894703806400,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨5271180249550190,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨58750522078230406,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t4592 : CornerProof.Search := .done
theorem check4592 : FifthStrict.CornerKernel.rawCheck f4592 t4592 c4592.box = true := by decide +kernel
theorem area4592 : StrictCut c4592 := physical c4592 f4592 t4592 check4592
def c4623 : Cut := ⟨4623,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13938446066027803,-13598483966856393),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f4623 : AnnotatedLeaf := [⟨⟨14700286949561604,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28633329065331730,[2, 7, 10, 1, 11, 8, 5, 4, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10950116193189723,[0, 9, 6, 2, 7, 10, 1, 5, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17773861829844878,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t4623 : CornerProof.Search := .done
theorem check4623 : FifthStrict.CornerKernel.rawCheck f4623 t4623 c4623.box = true := by decide +kernel
theorem area4623 : StrictCut c4623 := physical c4623 f4623 t4623 check4623
def cuts : List Cut := [c4476,c4477,c4493,c4496,c4498,c4499,c4500,c4529,c4531,c4552,c4558,c4574,c4575,c4576,c4587,c4588,c4592,c4623]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4476
  · exact area4477
  · exact area4493
  · exact area4496
  · exact area4498
  · exact area4499
  · exact area4500
  · exact area4529
  · exact area4531
  · exact area4552
  · exact area4558
  · exact area4574
  · exact area4575
  · exact area4576
  · exact area4587
  · exact area4588
  · exact area4592
  · exact area4623
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0419
