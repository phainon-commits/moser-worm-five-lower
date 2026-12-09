import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0208
def c4494 : Cut := ⟨4494,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9059876238286478),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f4494 : AnnotatedLeaf := [⟨⟨8906933922883382,[0, 6, 2, 10, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨20868106719208308,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨42282553395836245,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t4494 : CornerProof.Search := .done
def c4497 : Cut := ⟨4497,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4497 : AnnotatedLeaf := [⟨⟨29218627825659093,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18088091450616602,[0, 9, 6, 2, 7, 1, 11, 5, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨24750874761652239,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 3 5 true (.side 0 true) .terminal .terminal) .terminal))⟩]
def t4497 : CornerProof.Search := .done
def c4502 : Cut := ⟨4502,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f4502 : AnnotatedLeaf := [⟨⟨5137874282178650,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17146933685206480,[2, 7, 1, 3, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨49772786070542805,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4502 : CornerProof.Search := .done
def c4503 : Cut := ⟨4503,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4503 : AnnotatedLeaf := [⟨⟨29218627825659093,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18088091450616602,[0, 9, 6, 2, 7, 1, 11, 5, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24750874761652239,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t4503 : CornerProof.Search := .done
def c4505 : Cut := ⟨4505,[(74279496396298625,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f4505 : AnnotatedLeaf := [⟨⟨29218627825659093,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18088091450616602,[0, 9, 6, 2, 7, 1, 11, 5, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨24750874761652239,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 3 5 true (.side 0 true) .terminal .terminal) .terminal))⟩]
def t4505 : CornerProof.Search := .done
def c4517 : Cut := ⟨4517,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-7534522176590841,-6458161865649292),(-11558711371827934,-10878787173485114),(-8072702332061615,-7534522176590841),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4517 : AnnotatedLeaf := [⟨⟨14514745547928221,[2, 10, 1, 3, 4, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨16552938908673153,[2, 10, 1, 8, 4, 0, 9, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨40989909581326561,[2, 1, 8, 4, 0, 9, 6]⟩,.terminal⟩]
def t4517 : CornerProof.Search := .done
def c4527 : Cut := ⟨4527,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f4527 : AnnotatedLeaf := [⟨⟨15459567818485254,[9, 6, 2, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨51663653545653680,[9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4934372673789001,[9, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t4527 : CornerProof.Search := .done
def c4542 : Cut := ⟨4542,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f4542 : AnnotatedLeaf := [⟨⟨25791483481139088,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨45622253327975433,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨643857228813414,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t4542 : CornerProof.Search := .done
def c4557 : Cut := ⟨4557,[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9552697759606245),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f4557 : AnnotatedLeaf := [⟨⟨6560919957915048,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨20997693871347018,[0, 9, 6, 2, 7, 1, 11, 3, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨44498980208665868,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t4557 : CornerProof.Search := .done
def c4561 : Cut := ⟨4561,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f4561 : AnnotatedLeaf := [⟨⟨36171034746427165,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12254432071964543,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23632127219536226,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t4561 : CornerProof.Search := .done
def c4562 : Cut := ⟨4562,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f4562 : AnnotatedLeaf := [⟨⟨36171034746427165,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨12254432071964543,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23632127219536226,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t4562 : CornerProof.Search := .done
def c4563 : Cut := ⟨4563,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f4563 : AnnotatedLeaf := [⟨⟨36171034746427165,[0, 9, 6, 2, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12254432071964543,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23632127219536226,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t4563 : CornerProof.Search := .done
def c4567 : Cut := ⟨4567,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f4567 : AnnotatedLeaf := [⟨⟨8715607247712222,[6, 2, 1, 11, 8, 12, 0, 9]⟩,.terminal⟩,⟨⟨30354266460451131,[0, 9, 6, 2, 7, 1, 11, 3, 8, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨32987720329764581,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t4567 : CornerProof.Search := .done
def c4570 : Cut := ⟨4570,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f4570 : AnnotatedLeaf := [⟨⟨48411249062454492,[0, 6, 2, 7, 1, 11, 12]⟩,.terminal⟩,⟨⟨5820593103067567,[12, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17825751872405876,[0, 6, 2, 7, 1, 8, 12]⟩,.terminal⟩]
def t4570 : CornerProof.Search := .done
def c4571 : Cut := ⟨4571,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f4571 : AnnotatedLeaf := [⟨⟨895387159112134,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨22211157013543028,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨48951049865272773,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 4]⟩,(.cut 3 9 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t4571 : CornerProof.Search := .done
def c4583 : Cut := ⟨4583,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]⟩
def f4583 : AnnotatedLeaf := [⟨⟨1579225327804710,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23006873099775584,[6, 2, 10, 1, 11, 3, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨47471495610347641,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4583 : CornerProof.Search := .done
def c4584 : Cut := ⟨4584,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f4584 : AnnotatedLeaf := [⟨⟨895387159112134,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨22211157013543028,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨48951049865272773,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 4]⟩,(.cut 3 9 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t4584 : CornerProof.Search := .done
def c4586 : Cut := ⟨4586,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]⟩
def f4586 : AnnotatedLeaf := [⟨⟨1579225327804710,[0, 9, 6, 2, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23006873099775584,[6, 2, 10, 1, 11, 3, 4, 0, 9]⟩,(.rotate 2 .terminal)⟩,⟨⟨47471495610347641,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4586 : CornerProof.Search := .done
def cuts : List Cut := [c4494,c4497,c4502,c4503,c4505,c4517,c4527,c4542,c4557,c4561,c4562,c4563,c4567,c4570,c4571,c4583,c4584,c4586]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4494,t4494,c4494.box),(f4497,t4497,c4497.box),(f4502,t4502,c4502.box),(f4503,t4503,c4503.box),(f4505,t4505,c4505.box),(f4517,t4517,c4517.box),(f4527,t4527,c4527.box),(f4542,t4542,c4542.box),(f4557,t4557,c4557.box),(f4561,t4561,c4561.box),(f4562,t4562,c4562.box),(f4563,t4563,c4563.box),(f4567,t4567,c4567.box),(f4570,t4570,c4570.box),(f4571,t4571,c4571.box),(f4583,t4583,c4583.box),(f4584,t4584,c4584.box),(f4586,t4586,c4586.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4494 : FifthStrict.CornerKernel.rawCheck f4494 t4494 c4494.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4494 : StrictCut c4494 := physical c4494 f4494 t4494 check4494
theorem check4497 : FifthStrict.CornerKernel.rawCheck f4497 t4497 c4497.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4497 : StrictCut c4497 := physical c4497 f4497 t4497 check4497
theorem check4502 : FifthStrict.CornerKernel.rawCheck f4502 t4502 c4502.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4502 : StrictCut c4502 := physical c4502 f4502 t4502 check4502
theorem check4503 : FifthStrict.CornerKernel.rawCheck f4503 t4503 c4503.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4503 : StrictCut c4503 := physical c4503 f4503 t4503 check4503
theorem check4505 : FifthStrict.CornerKernel.rawCheck f4505 t4505 c4505.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4505 : StrictCut c4505 := physical c4505 f4505 t4505 check4505
theorem check4517 : FifthStrict.CornerKernel.rawCheck f4517 t4517 c4517.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4517 : StrictCut c4517 := physical c4517 f4517 t4517 check4517
theorem check4527 : FifthStrict.CornerKernel.rawCheck f4527 t4527 c4527.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4527 : StrictCut c4527 := physical c4527 f4527 t4527 check4527
theorem check4542 : FifthStrict.CornerKernel.rawCheck f4542 t4542 c4542.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4542 : StrictCut c4542 := physical c4542 f4542 t4542 check4542
theorem check4557 : FifthStrict.CornerKernel.rawCheck f4557 t4557 c4557.box = true := check_of_batch batchCheckOK 8 rfl
theorem area4557 : StrictCut c4557 := physical c4557 f4557 t4557 check4557
theorem check4561 : FifthStrict.CornerKernel.rawCheck f4561 t4561 c4561.box = true := check_of_batch batchCheckOK 9 rfl
theorem area4561 : StrictCut c4561 := physical c4561 f4561 t4561 check4561
theorem check4562 : FifthStrict.CornerKernel.rawCheck f4562 t4562 c4562.box = true := check_of_batch batchCheckOK 10 rfl
theorem area4562 : StrictCut c4562 := physical c4562 f4562 t4562 check4562
theorem check4563 : FifthStrict.CornerKernel.rawCheck f4563 t4563 c4563.box = true := check_of_batch batchCheckOK 11 rfl
theorem area4563 : StrictCut c4563 := physical c4563 f4563 t4563 check4563
theorem check4567 : FifthStrict.CornerKernel.rawCheck f4567 t4567 c4567.box = true := check_of_batch batchCheckOK 12 rfl
theorem area4567 : StrictCut c4567 := physical c4567 f4567 t4567 check4567
theorem check4570 : FifthStrict.CornerKernel.rawCheck f4570 t4570 c4570.box = true := check_of_batch batchCheckOK 13 rfl
theorem area4570 : StrictCut c4570 := physical c4570 f4570 t4570 check4570
theorem check4571 : FifthStrict.CornerKernel.rawCheck f4571 t4571 c4571.box = true := check_of_batch batchCheckOK 14 rfl
theorem area4571 : StrictCut c4571 := physical c4571 f4571 t4571 check4571
theorem check4583 : FifthStrict.CornerKernel.rawCheck f4583 t4583 c4583.box = true := check_of_batch batchCheckOK 15 rfl
theorem area4583 : StrictCut c4583 := physical c4583 f4583 t4583 check4583
theorem check4584 : FifthStrict.CornerKernel.rawCheck f4584 t4584 c4584.box = true := check_of_batch batchCheckOK 16 rfl
theorem area4584 : StrictCut c4584 := physical c4584 f4584 t4584 check4584
theorem check4586 : FifthStrict.CornerKernel.rawCheck f4586 t4586 c4586.box = true := check_of_batch batchCheckOK 17 rfl
theorem area4586 : StrictCut c4586 := physical c4586 f4586 t4586 check4586
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4494
  · exact area4497
  · exact area4502
  · exact area4503
  · exact area4505
  · exact area4517
  · exact area4527
  · exact area4542
  · exact area4557
  · exact area4561
  · exact area4562
  · exact area4563
  · exact area4567
  · exact area4570
  · exact area4571
  · exact area4583
  · exact area4584
  · exact area4586
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0208
