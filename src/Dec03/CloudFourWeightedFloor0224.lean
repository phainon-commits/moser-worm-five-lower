import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0224
def c6555 : Cut := ⟨6555,[(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f6555 : AnnotatedLeaf := [⟨⟨3758432735989081,[9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨18563860073932930,[7, 0, 2, 3, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨49735301228005924,[9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t6555 : CornerProof.Search := .done
def c6556 : Cut := ⟨6556,[(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]⟩
def f6556 : AnnotatedLeaf := [⟨⟨1277451869691306,[7, 0, 8, 5, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨21409600926134473,[7, 0, 8, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨49370541242102155,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩]
def t6556 : CornerProof.Search := .done
def c6557 : Cut := ⟨6557,[(0,2358079250676146),(122030601222490594,123799160660497704),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f6557 : AnnotatedLeaf := [⟨⟨1277451869691306,[7, 0, 8, 5, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨21409600926134473,[7, 0, 8, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨49370541242102155,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩]
def t6557 : CornerProof.Search := .done
def c6602 : Cut := ⟨6602,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6602 : AnnotatedLeaf := [⟨⟨16932424767849692,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31863634689024644,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23261534581053598,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t6602 : CornerProof.Search := .done
def c6613 : Cut := ⟨6613,[(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(0,3537118876014220),(16318180760227669,17678029156913308),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6613 : AnnotatedLeaf := [⟨⟨1619510999249059,[2, 7, 10, 11, 3, 5, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31289288899163828,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨39148794139515048,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6613 : CornerProof.Search := .done
def c6654 : Cut := ⟨6654,[(58951981266903670,61310060517579817),(205152894808824767,212227132560853208),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6189071787913905,-5919981710178518),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f6654 : AnnotatedLeaf := [⟨⟨23192145712068459,[0, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨940091906626046,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨47925356419233429,[0, 9, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t6654 : CornerProof.Search := .done
def c6665 : Cut := ⟨6665,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(0,3537118876014220),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8673027118358518),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f6665 : AnnotatedLeaf := [⟨⟨16033366402403147,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨6953387977957510,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨49070839657567277,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6665 : CornerProof.Search := .done
def c6676 : Cut := ⟨6676,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-9124324550394001),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f6676 : AnnotatedLeaf := [⟨⟨16033366402403147,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨6953387977957510,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨49070839657567277,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6676 : CornerProof.Search := .done
def c6680 : Cut := ⟨6680,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8642744193888138),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f6680 : AnnotatedLeaf := [⟨⟨16033366402403147,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨6953387977957510,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨49070839657567277,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6680 : CornerProof.Search := .done
def c6692 : Cut := ⟨6692,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6692 : AnnotatedLeaf := [⟨⟨31635647087197672,[4, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25362565145561717,[4, 0, 6, 2, 7, 10, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15059381805168545,[4, 0, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t6692 : CornerProof.Search := .done
def c6706 : Cut := ⟨6706,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]⟩
def f6706 : AnnotatedLeaf := [⟨⟨4700670373650389,[4, 9, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23562236181178236,[4, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨43794687483099309,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 1 6 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6706 : CornerProof.Search := .done
def c6716 : Cut := ⟨6716,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f6716 : AnnotatedLeaf := [⟨⟨8655686674526073,[4, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨59977368837655050,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 1 6 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3424538525746811,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩]
def t6716 : CornerProof.Search := .done
def c6743 : Cut := ⟨6743,[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6743 : AnnotatedLeaf := [⟨⟨15331677494030516,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨45164543202416139,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11561373341481280,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.rotate 6 .terminal)⟩]
def t6743 : CornerProof.Search := .done
def c6765 : Cut := ⟨6765,[(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6765 : AnnotatedLeaf := [⟨⟨5225226311586036,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨41304465375758810,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25527902350583088,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t6765 : CornerProof.Search := .done
def c6774 : Cut := ⟨6774,[(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6774 : AnnotatedLeaf := [⟨⟨5225226311586036,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨41304465375758810,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25527902350583088,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t6774 : CornerProof.Search := .done
def c6778 : Cut := ⟨6778,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f6778 : AnnotatedLeaf := [⟨⟨29400299647920299,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3840909930182487,[0, 6, 2, 7, 1, 5, 12]⟩,.terminal⟩,⟨⟨38816384459825148,[0, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t6778 : CornerProof.Search := .done
def c6780 : Cut := ⟨6780,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f6780 : AnnotatedLeaf := [⟨⟨14420292324062863,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨30503736896858292,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨27133564817006780,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩]
def t6780 : CornerProof.Search := .done
def c6782 : Cut := ⟨6782,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f6782 : AnnotatedLeaf := [⟨⟨7148574353049105,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10172738620524632,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨54736281064354197,[0, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t6782 : CornerProof.Search := .done
def cuts : List Cut := [c6555,c6556,c6557,c6602,c6613,c6654,c6665,c6676,c6680,c6692,c6706,c6716,c6743,c6765,c6774,c6778,c6780,c6782]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6555,t6555,c6555.box),(f6556,t6556,c6556.box),(f6557,t6557,c6557.box),(f6602,t6602,c6602.box),(f6613,t6613,c6613.box),(f6654,t6654,c6654.box),(f6665,t6665,c6665.box),(f6676,t6676,c6676.box),(f6680,t6680,c6680.box),(f6692,t6692,c6692.box),(f6706,t6706,c6706.box),(f6716,t6716,c6716.box),(f6743,t6743,c6743.box),(f6765,t6765,c6765.box),(f6774,t6774,c6774.box),(f6778,t6778,c6778.box),(f6780,t6780,c6780.box),(f6782,t6782,c6782.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6555 : FifthStrict.CornerKernel.rawCheck f6555 t6555 c6555.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6555 : StrictCut c6555 := physical c6555 f6555 t6555 check6555
theorem check6556 : FifthStrict.CornerKernel.rawCheck f6556 t6556 c6556.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6556 : StrictCut c6556 := physical c6556 f6556 t6556 check6556
theorem check6557 : FifthStrict.CornerKernel.rawCheck f6557 t6557 c6557.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6557 : StrictCut c6557 := physical c6557 f6557 t6557 check6557
theorem check6602 : FifthStrict.CornerKernel.rawCheck f6602 t6602 c6602.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6602 : StrictCut c6602 := physical c6602 f6602 t6602 check6602
theorem check6613 : FifthStrict.CornerKernel.rawCheck f6613 t6613 c6613.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6613 : StrictCut c6613 := physical c6613 f6613 t6613 check6613
theorem check6654 : FifthStrict.CornerKernel.rawCheck f6654 t6654 c6654.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6654 : StrictCut c6654 := physical c6654 f6654 t6654 check6654
theorem check6665 : FifthStrict.CornerKernel.rawCheck f6665 t6665 c6665.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6665 : StrictCut c6665 := physical c6665 f6665 t6665 check6665
theorem check6676 : FifthStrict.CornerKernel.rawCheck f6676 t6676 c6676.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6676 : StrictCut c6676 := physical c6676 f6676 t6676 check6676
theorem check6680 : FifthStrict.CornerKernel.rawCheck f6680 t6680 c6680.box = true := check_of_batch batchCheckOK 8 rfl
theorem area6680 : StrictCut c6680 := physical c6680 f6680 t6680 check6680
theorem check6692 : FifthStrict.CornerKernel.rawCheck f6692 t6692 c6692.box = true := check_of_batch batchCheckOK 9 rfl
theorem area6692 : StrictCut c6692 := physical c6692 f6692 t6692 check6692
theorem check6706 : FifthStrict.CornerKernel.rawCheck f6706 t6706 c6706.box = true := check_of_batch batchCheckOK 10 rfl
theorem area6706 : StrictCut c6706 := physical c6706 f6706 t6706 check6706
theorem check6716 : FifthStrict.CornerKernel.rawCheck f6716 t6716 c6716.box = true := check_of_batch batchCheckOK 11 rfl
theorem area6716 : StrictCut c6716 := physical c6716 f6716 t6716 check6716
theorem check6743 : FifthStrict.CornerKernel.rawCheck f6743 t6743 c6743.box = true := check_of_batch batchCheckOK 12 rfl
theorem area6743 : StrictCut c6743 := physical c6743 f6743 t6743 check6743
theorem check6765 : FifthStrict.CornerKernel.rawCheck f6765 t6765 c6765.box = true := check_of_batch batchCheckOK 13 rfl
theorem area6765 : StrictCut c6765 := physical c6765 f6765 t6765 check6765
theorem check6774 : FifthStrict.CornerKernel.rawCheck f6774 t6774 c6774.box = true := check_of_batch batchCheckOK 14 rfl
theorem area6774 : StrictCut c6774 := physical c6774 f6774 t6774 check6774
theorem check6778 : FifthStrict.CornerKernel.rawCheck f6778 t6778 c6778.box = true := check_of_batch batchCheckOK 15 rfl
theorem area6778 : StrictCut c6778 := physical c6778 f6778 t6778 check6778
theorem check6780 : FifthStrict.CornerKernel.rawCheck f6780 t6780 c6780.box = true := check_of_batch batchCheckOK 16 rfl
theorem area6780 : StrictCut c6780 := physical c6780 f6780 t6780 check6780
theorem check6782 : FifthStrict.CornerKernel.rawCheck f6782 t6782 c6782.box = true := check_of_batch batchCheckOK 17 rfl
theorem area6782 : StrictCut c6782 := physical c6782 f6782 t6782 check6782
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6555
  · exact area6556
  · exact area6557
  · exact area6602
  · exact area6613
  · exact area6654
  · exact area6665
  · exact area6676
  · exact area6680
  · exact area6692
  · exact area6706
  · exact area6716
  · exact area6743
  · exact area6765
  · exact area6774
  · exact area6778
  · exact area6780
  · exact area6782
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0224
