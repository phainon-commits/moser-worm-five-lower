import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0217
def c5770 : Cut := ⟨5770,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(0,3537118876014220),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-271993638487145)]⟩
def f5770 : AnnotatedLeaf := [⟨⟨20571174812115764,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨11201648069043482,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨40284771156768688,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t5770 : CornerProof.Search := .done
def c5774 : Cut := ⟨5774,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-8851277429882021),(-2719696793371279,-1359848396685640),(-2152720621883098,-304955664303855)]⟩
def f5774 : AnnotatedLeaf := [⟨⟨15854951167080258,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨11533552408826394,[6, 2, 10, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨44669090462021282,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t5774 : CornerProof.Search := .done
def c5780 : Cut := ⟨5780,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f5780 : AnnotatedLeaf := [⟨⟨53618921297880433,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14493990727080638,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3944682012966864,[0, 6, 2, 7, 10, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t5780 : CornerProof.Search := .done
def c5783 : Cut := ⟨5783,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5783 : AnnotatedLeaf := [⟨⟨12907469294143201,[2, 7, 1, 11, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16062711297147708,[2, 7, 10, 1, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨43087413446637026,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5783 : CornerProof.Search := .done
def c5787 : Cut := ⟨5787,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-14958332363542032,-14278408165199213),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-8851277429882021),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f5787 : AnnotatedLeaf := [⟨⟨19853254338191970,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3511294860162160,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨48693044839573804,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5787 : CornerProof.Search := .done
def c5811 : Cut := ⟨5811,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-13598483966856393,-12918559768513574),(-9687242798473938,-9418152720738551),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5811 : AnnotatedLeaf := [⟨⟨4987807419927763,[6, 2, 10, 1, 8, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18450598866760204,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨48619187751239967,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5811 : CornerProof.Search := .done
def c5814 : Cut := ⟨5814,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f5814 : AnnotatedLeaf := [⟨⟨13803169903789401,[0, 6, 2, 7, 10, 1, 3, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨40185754510958162,[6, 2, 7, 10, 1, 8, 12, 4, 0]⟩,.terminal⟩,⟨⟨18068669623180371,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩]
def t5814 : CornerProof.Search := .done
def c5819 : Cut := ⟨5819,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5819 : AnnotatedLeaf := [⟨⟨34276072497098645,[2, 7, 10, 1, 8, 12, 9, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨16326672963857821,[9, 6, 2, 7, 10, 1, 3, 12]⟩,.terminal⟩,⟨⟨21454848576971469,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩]
def t5819 : CornerProof.Search := .done
def c5822 : Cut := ⟨5822,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f5822 : AnnotatedLeaf := [⟨⟨19395880001020892,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13015728046965032,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨39645985989942010,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12, 4]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 5 true (.side 5 true) (.cut 3 5 true (.side 0 true) .terminal .terminal) .terminal))⟩]
def t5822 : CornerProof.Search := .done
def c5825 : Cut := ⟨5825,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f5825 : AnnotatedLeaf := [⟨⟨4302034144547298,[0, 6, 2, 7, 1, 11, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨16791890626024739,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨50963669267355897,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t5825 : CornerProof.Search := .done
def c5837 : Cut := ⟨5837,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f5837 : AnnotatedLeaf := [⟨⟨4302034144547298,[0, 6, 2, 7, 1, 11, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨16791890626024739,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨50963669267355897,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩]
def t5837 : CornerProof.Search := .done
def c5841 : Cut := ⟨5841,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-13598483966856393,-12918559768513574),(-9687242798473938,-9418152720738551),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5841 : AnnotatedLeaf := [⟨⟨4987807419927763,[6, 2, 10, 1, 8, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18450598866760204,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨48619187751239967,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5841 : CornerProof.Search := .done
def c5844 : Cut := ⟨5844,[(70742377520284405,71331897332953441),(341331971535372243,343100530973379353),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7534522176590841,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-8341792409797002),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f5844 : AnnotatedLeaf := [⟨⟨25424791031991357,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨34488778588363264,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12144024417573314,[0, 6, 2, 10, 1, 5, 12]⟩,.terminal⟩]
def t5844 : CornerProof.Search := .done
def c5855 : Cut := ⟨5855,[(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7534522176590841,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f5855 : AnnotatedLeaf := [⟨⟨26099177406073978,[6, 2, 7, 10, 1, 11, 5, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24234394534453205,[2, 7, 10, 1, 3, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨21724022097400752,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t5855 : CornerProof.Search := .done
def c5856 : Cut := ⟨5856,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f5856 : AnnotatedLeaf := [⟨⟨15528616374913320,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9054900445245377,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨47474077217769238,[2, 7, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t5856 : CornerProof.Search := .done
def c5858 : Cut := ⟨5858,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f5858 : AnnotatedLeaf := [⟨⟨14763490394674527,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5807022640497592,[6, 2, 7, 1, 11, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨51487081002755816,[6, 2, 7, 1, 8, 5, 12, 0]⟩,.terminal⟩]
def t5858 : CornerProof.Search := .done
def c5872 : Cut := ⟨5872,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-8072702332061615),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f5872 : AnnotatedLeaf := [⟨⟨247804120341395,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨20684585538796118,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨51125204378790422,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,.terminal⟩]
def t5872 : CornerProof.Search := .done
def c5881 : Cut := ⟨5881,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-10198862975142295,-9518938776799475),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f5881 : AnnotatedLeaf := [⟨⟨10797768785283004,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9380085414384252,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨51879739838260678,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t5881 : CornerProof.Search := .done
def cuts : List Cut := [c5770,c5774,c5780,c5783,c5787,c5811,c5814,c5819,c5822,c5825,c5837,c5841,c5844,c5855,c5856,c5858,c5872,c5881]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5770,t5770,c5770.box),(f5774,t5774,c5774.box),(f5780,t5780,c5780.box),(f5783,t5783,c5783.box),(f5787,t5787,c5787.box),(f5811,t5811,c5811.box),(f5814,t5814,c5814.box),(f5819,t5819,c5819.box),(f5822,t5822,c5822.box),(f5825,t5825,c5825.box),(f5837,t5837,c5837.box),(f5841,t5841,c5841.box),(f5844,t5844,c5844.box),(f5855,t5855,c5855.box),(f5856,t5856,c5856.box),(f5858,t5858,c5858.box),(f5872,t5872,c5872.box),(f5881,t5881,c5881.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5770 : FifthStrict.CornerKernel.rawCheck f5770 t5770 c5770.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5770 : StrictCut c5770 := physical c5770 f5770 t5770 check5770
theorem check5774 : FifthStrict.CornerKernel.rawCheck f5774 t5774 c5774.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5774 : StrictCut c5774 := physical c5774 f5774 t5774 check5774
theorem check5780 : FifthStrict.CornerKernel.rawCheck f5780 t5780 c5780.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5780 : StrictCut c5780 := physical c5780 f5780 t5780 check5780
theorem check5783 : FifthStrict.CornerKernel.rawCheck f5783 t5783 c5783.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5783 : StrictCut c5783 := physical c5783 f5783 t5783 check5783
theorem check5787 : FifthStrict.CornerKernel.rawCheck f5787 t5787 c5787.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5787 : StrictCut c5787 := physical c5787 f5787 t5787 check5787
theorem check5811 : FifthStrict.CornerKernel.rawCheck f5811 t5811 c5811.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5811 : StrictCut c5811 := physical c5811 f5811 t5811 check5811
theorem check5814 : FifthStrict.CornerKernel.rawCheck f5814 t5814 c5814.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5814 : StrictCut c5814 := physical c5814 f5814 t5814 check5814
theorem check5819 : FifthStrict.CornerKernel.rawCheck f5819 t5819 c5819.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5819 : StrictCut c5819 := physical c5819 f5819 t5819 check5819
theorem check5822 : FifthStrict.CornerKernel.rawCheck f5822 t5822 c5822.box = true := check_of_batch batchCheckOK 8 rfl
theorem area5822 : StrictCut c5822 := physical c5822 f5822 t5822 check5822
theorem check5825 : FifthStrict.CornerKernel.rawCheck f5825 t5825 c5825.box = true := check_of_batch batchCheckOK 9 rfl
theorem area5825 : StrictCut c5825 := physical c5825 f5825 t5825 check5825
theorem check5837 : FifthStrict.CornerKernel.rawCheck f5837 t5837 c5837.box = true := check_of_batch batchCheckOK 10 rfl
theorem area5837 : StrictCut c5837 := physical c5837 f5837 t5837 check5837
theorem check5841 : FifthStrict.CornerKernel.rawCheck f5841 t5841 c5841.box = true := check_of_batch batchCheckOK 11 rfl
theorem area5841 : StrictCut c5841 := physical c5841 f5841 t5841 check5841
theorem check5844 : FifthStrict.CornerKernel.rawCheck f5844 t5844 c5844.box = true := check_of_batch batchCheckOK 12 rfl
theorem area5844 : StrictCut c5844 := physical c5844 f5844 t5844 check5844
theorem check5855 : FifthStrict.CornerKernel.rawCheck f5855 t5855 c5855.box = true := check_of_batch batchCheckOK 13 rfl
theorem area5855 : StrictCut c5855 := physical c5855 f5855 t5855 check5855
theorem check5856 : FifthStrict.CornerKernel.rawCheck f5856 t5856 c5856.box = true := check_of_batch batchCheckOK 14 rfl
theorem area5856 : StrictCut c5856 := physical c5856 f5856 t5856 check5856
theorem check5858 : FifthStrict.CornerKernel.rawCheck f5858 t5858 c5858.box = true := check_of_batch batchCheckOK 15 rfl
theorem area5858 : StrictCut c5858 := physical c5858 f5858 t5858 check5858
theorem check5872 : FifthStrict.CornerKernel.rawCheck f5872 t5872 c5872.box = true := check_of_batch batchCheckOK 16 rfl
theorem area5872 : StrictCut c5872 := physical c5872 f5872 t5872 check5872
theorem check5881 : FifthStrict.CornerKernel.rawCheck f5881 t5881 c5881.box = true := check_of_batch batchCheckOK 17 rfl
theorem area5881 : StrictCut c5881 := physical c5881 f5881 t5881 check5881
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5770
  · exact area5774
  · exact area5780
  · exact area5783
  · exact area5787
  · exact area5811
  · exact area5814
  · exact area5819
  · exact area5822
  · exact area5825
  · exact area5837
  · exact area5841
  · exact area5844
  · exact area5855
  · exact area5856
  · exact area5858
  · exact area5872
  · exact area5881
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0217
