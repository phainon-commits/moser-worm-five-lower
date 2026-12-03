import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0612
def c6561 : Cut := ⟨6561,[(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f6561 : AnnotatedLeaf := [⟨⟨8110972624658315,[7, 0, 9, 5, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨1374110359956799,[7, 0, 9, 5, 10, 1, 4]⟩,.terminal⟩,⟨⟨2695236266614351,[9, 3, 10, 1, 6, 4, 7, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨30385301522088079,[7, 0, 9, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨29491973264610390,[0, 9, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t6561 : CornerProof.Search := .done
theorem check6561 : FifthStrict.CornerKernel.rawCheck f6561 t6561 c6561.box = true := by decide +kernel
theorem area6561 : StrictCut c6561 := physical c6561 f6561 t6561 check6561
def c6628 : Cut := ⟨6628,[(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-9687242798473938,-9149062643003164),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6628 : AnnotatedLeaf := [⟨⟨14918243733588578,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3949332037570002,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2592169407558141,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨11945825249370786,[0, 9, 6, 2, 7, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨38652023609840426,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t6628 : CornerProof.Search := .done
theorem check6628 : FifthStrict.CornerKernel.rawCheck f6628 t6628 c6628.box = true := by decide +kernel
theorem area6628 : StrictCut c6628 := physical c6628 f6628 t6628 check6628
def c6678 : Cut := ⟨6678,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8717718679332722),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f6678 : AnnotatedLeaf := [⟨⟨4996825860167174,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5328388863127128,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12569261067803476,[0, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3015461295382813,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨46147656951447343,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t6678 : CornerProof.Search := .done
theorem check6678 : FifthStrict.CornerKernel.rawCheck f6678 t6678 c6678.box = true := by decide +kernel
theorem area6678 : StrictCut c6678 := physical c6678 f6678 t6678 check6678
def c6679 : Cut := ⟨6679,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8694577383007441),(-4079545190056918,-2719696793371279),(-2152720621883098,-47684833430539)]⟩
def f6679 : AnnotatedLeaf := [⟨⟨6562402752522758,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4621971514778390,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11717894889977533,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2042227144855141,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨47113097735794112,[2, 7, 10, 1, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t6679 : CornerProof.Search := .done
theorem check6679 : FifthStrict.CornerKernel.rawCheck f6679 t6679 c6679.box = true := by decide +kernel
theorem area6679 : StrictCut c6679 := physical c6679 f6679 t6679 check6679
def c6682 : Cut := ⟨6682,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8642743473312198),(-2719696793371279,-1359848396685640),(-2152720621883098,-32560665017918)]⟩
def f6682 : AnnotatedLeaf := [⟨⟨4996825860167174,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5328388863127128,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12569261067803476,[0, 6, 2, 7, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3015461295382813,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨46147656951447343,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t6682 : CornerProof.Search := .done
theorem check6682 : FifthStrict.CornerKernel.rawCheck f6682 t6682 c6682.box = true := by decide +kernel
theorem area6682 : StrictCut c6682 := physical c6682 f6682 t6682 check6682
def c6696 : Cut := ⟨6696,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f6696 : AnnotatedLeaf := [⟨⟨16823736607001253,[4, 9, 6, 2, 7, 1, 11, 8]⟩,(.rotate 4 .terminal)⟩,⟨⟨8180111517669626,[4, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25111012538704891,[4, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1556225623095488,[4, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20386507751456675,[2, 7, 10, 1, 11, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t6696 : CornerProof.Search := .done
theorem check6696 : FifthStrict.CornerKernel.rawCheck f6696 t6696 c6696.box = true := by decide +kernel
theorem area6696 : StrictCut c6696 := physical c6696 f6696 t6696 check6696
def c6698 : Cut := ⟨6698,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6698 : AnnotatedLeaf := [⟨⟨10924632027176525,[4, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29301586321824665,[4, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11134066487708475,[4, 0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 6 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15405646142925570,[2, 7, 10, 1, 11, 3, 5, 4, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5291663058292698,[2, 7, 10, 1, 11, 8, 5, 4, 9]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t6698 : CornerProof.Search := .done
theorem check6698 : FifthStrict.CornerKernel.rawCheck f6698 t6698 c6698.box = true := by decide +kernel
theorem area6698 : StrictCut c6698 := physical c6698 f6698 t6698 check6698
def c6700 : Cut := ⟨6700,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f6700 : AnnotatedLeaf := [⟨⟨28403685880242404,[2, 7, 10, 1, 11, 8, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨7295610820749242,[4, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨14065318371195420,[2, 7, 10, 1, 11, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9086067723481317,[2, 7, 10, 1, 8, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13206911242259551,[4, 9, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t6700 : CornerProof.Search := .done
theorem check6700 : FifthStrict.CornerKernel.rawCheck f6700 t6700 c6700.box = true := by decide +kernel
theorem area6700 : StrictCut c6700 := physical c6700 f6700 t6700 check6700
def c6702 : Cut := ⟨6702,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6702 : AnnotatedLeaf := [⟨⟨28403685880242404,[2, 7, 10, 1, 11, 8, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨7295610820749242,[4, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14065318371195420,[2, 7, 10, 1, 11, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9086067723481317,[2, 7, 10, 1, 8, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13206911242259551,[4, 9, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t6702 : CornerProof.Search := .done
theorem check6702 : FifthStrict.CornerKernel.rawCheck f6702 t6702 c6702.box = true := by decide +kernel
theorem area6702 : StrictCut c6702 := physical c6702 f6702 t6702 check6702
def c6708 : Cut := ⟨6708,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-19377839652770359,-19207858603184654),(-9687242798473938,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f6708 : AnnotatedLeaf := [⟨⟨28403685880242404,[2, 7, 10, 1, 11, 8, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨7295610820749242,[4, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14065318371195420,[2, 7, 10, 1, 11, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9086067723481317,[2, 7, 10, 1, 8, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13206911242259551,[4, 9, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t6708 : CornerProof.Search := .done
theorem check6708 : FifthStrict.CornerKernel.rawCheck f6708 t6708 c6708.box = true := by decide +kernel
theorem area6708 : StrictCut c6708 := physical c6708 f6708 t6708 check6708
def c6709 : Cut := ⟨6709,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-19377839652770359,-19207858603184654),(-9687242798473938,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f6709 : AnnotatedLeaf := [⟨⟨28403685880242404,[2, 7, 10, 1, 11, 8, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨7295610820749242,[4, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14065318371195420,[2, 7, 10, 1, 11, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9086067723481317,[2, 7, 10, 1, 8, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13206911242259551,[4, 9, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t6709 : CornerProof.Search := .done
theorem check6709 : FifthStrict.CornerKernel.rawCheck f6709 t6709 c6709.box = true := by decide +kernel
theorem area6709 : StrictCut c6709 := physical c6709 f6709 t6709 check6709
def c6710 : Cut := ⟨6710,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f6710 : AnnotatedLeaf := [⟨⟨28403685880242404,[2, 7, 10, 1, 11, 8, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨7295610820749242,[4, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14065318371195420,[2, 7, 10, 1, 11, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9086067723481317,[2, 7, 10, 1, 8, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13206911242259551,[4, 9, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t6710 : CornerProof.Search := .done
theorem check6710 : FifthStrict.CornerKernel.rawCheck f6710 t6710 c6710.box = true := by decide +kernel
theorem area6710 : StrictCut c6710 := physical c6710 f6710 t6710 check6710
def c6711 : Cut := ⟨6711,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-19207858603184654,-19037877553598949),(-9687242798473938,-8610882487532389),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f6711 : AnnotatedLeaf := [⟨⟨28403685880242404,[2, 7, 10, 1, 11, 8, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨7295610820749242,[4, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14065318371195420,[2, 7, 10, 1, 11, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9086067723481317,[2, 7, 10, 1, 8, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13206911242259551,[4, 9, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t6711 : CornerProof.Search := .done
theorem check6711 : FifthStrict.CornerKernel.rawCheck f6711 t6711 c6711.box = true := by decide +kernel
theorem area6711 : StrictCut c6711 := physical c6711 f6711 t6711 check6711
def c6714 : Cut := ⟨6714,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]⟩
def f6714 : AnnotatedLeaf := [⟨⟨28403685880242404,[2, 7, 10, 1, 11, 8, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨7295610820749242,[4, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14065318371195420,[2, 7, 10, 1, 11, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9086067723481317,[2, 7, 10, 1, 8, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13206911242259551,[4, 9, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t6714 : CornerProof.Search := .done
theorem check6714 : FifthStrict.CornerKernel.rawCheck f6714 t6714 c6714.box = true := by decide +kernel
theorem area6714 : StrictCut c6714 := physical c6714 f6714 t6714 check6714
def c6717 : Cut := ⟨6717,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2160401240831599)]⟩
def f6717 : AnnotatedLeaf := [⟨⟨28403685880242404,[2, 7, 10, 1, 11, 8, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨7295610820749242,[4, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨14065318371195420,[2, 7, 10, 1, 11, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9086067723481317,[2, 7, 10, 1, 8, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13206911242259551,[4, 9, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t6717 : CornerProof.Search := .done
theorem check6717 : FifthStrict.CornerKernel.rawCheck f6717 t6717 c6717.box = true := by decide +kernel
theorem area6717 : StrictCut c6717 := physical c6717 f6717 t6717 check6717
def c6718 : Cut := ⟨6718,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]⟩
def f6718 : AnnotatedLeaf := [⟨⟨7056826307921200,[4, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨30536707167777429,[4, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2660998607871386,[4, 9, 2, 7, 10, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18268214917565336,[4, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨13534847036792582,[4, 9, 6, 2, 7, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩]
def t6718 : CornerProof.Search := .done
theorem check6718 : FifthStrict.CornerKernel.rawCheck f6718 t6718 c6718.box = true := by decide +kernel
theorem area6718 : StrictCut c6718 := physical c6718 f6718 t6718 check6718
def c6719 : Cut := ⟨6719,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6719 : AnnotatedLeaf := [⟨⟨7056826307921200,[4, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨30536707167777429,[4, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2660998607871386,[4, 9, 2, 7, 10, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18268214917565336,[4, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨13534847036792582,[4, 9, 6, 2, 7, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩]
def t6719 : CornerProof.Search := .done
theorem check6719 : FifthStrict.CornerKernel.rawCheck f6719 t6719 c6719.box = true := by decide +kernel
theorem area6719 : StrictCut c6719 := physical c6719 f6719 t6719 check6719
def c6733 : Cut := ⟨6733,[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6733 : AnnotatedLeaf := [⟨⟨8856440428552433,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨3053745062749600,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11697296373748558,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7431055614060501,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨41019056558816842,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6733 : CornerProof.Search := .done
theorem check6733 : FifthStrict.CornerKernel.rawCheck f6733 t6733 c6733.box = true := by decide +kernel
theorem area6733 : StrictCut c6733 := physical c6733 f6733 t6733 check6733
def cuts : List Cut := [c6561,c6628,c6678,c6679,c6682,c6696,c6698,c6700,c6702,c6708,c6709,c6710,c6711,c6714,c6717,c6718,c6719,c6733]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6561
  · exact area6628
  · exact area6678
  · exact area6679
  · exact area6682
  · exact area6696
  · exact area6698
  · exact area6700
  · exact area6702
  · exact area6708
  · exact area6709
  · exact area6710
  · exact area6711
  · exact area6714
  · exact area6717
  · exact area6718
  · exact area6719
  · exact area6733
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0612
