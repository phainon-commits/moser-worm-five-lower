import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0998
def c15233 : Cut := ⟨15233,[(56593902016227524,58951981266903670),(328952055469322472,332489174345336692),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-6458161865649292),(2719696793371278,10878787173485113),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f15233 : AnnotatedLeaf := [⟨⟨8570184070189390,[2, 7, 10, 3, 1, 5, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨11343635612540180,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9230486787517298,[0, 9, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26025413055863668,[2, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨16887874511817397,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t15233 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done (.branch (0,0) (.branch (2,1) .done (.branch (0,3) .done .done)) (.branch (0,3) .done (.branch (1,3) .done .done)))))
def c15510 : Cut := ⟨15510,[(70742377520284405,75458536021636699),(341331971535372243,343100530973379353),(0,14148475504056880),(14958332363542030,16318180760227669),(-9687242798473938,-9149062643003164),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f15510 : AnnotatedLeaf := [⟨⟨10592604097695207,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨26739649801465055,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨11447334128465727,[0, 6, 2, 7, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19542132273220725,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3735873737081220,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t15510 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) (.branch (2,0) .done (.branch (0,1) .done (.branch (1,0) .done .done)))))
def c15657 : Cut := ⟨15657,[(0,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f15657 : AnnotatedLeaf := [⟨⟨13381316862002478,[4, 7, 0, 8, 10, 1, 11]⟩,(.rotate 2 .terminal)⟩,⟨⟨1959576005671954,[4, 7, 0, 9, 10, 1, 11, 6]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19919788429416515,[4, 7, 0, 2, 5, 1, 11, 6]⟩,(.rotate 2 .terminal)⟩,⟨⟨19756910668832281,[9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17040002072004706,[9, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t15657 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done (.branch (1,3) (.branch (2,0) (.branch (0,3) (.branch (0,0) .done .done) .done) .done) .done))) .done)
def c15703 : Cut := ⟨15703,[(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(1768559438007110,3537118876014220),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-8159090380113836,-2719696793371279),(-6458161865649292,-2152720621883098),(-679924198342820,0),(-1076360310941549,0)]⟩
def f15703 : AnnotatedLeaf := [⟨⟨13570714843611619,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨35683175723522402,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨773094036929912,[0, 2, 10, 1, 8, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17490269512791011,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4540339921072990,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t15703 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (1,0) (.branch (0,1) .done (.branch (0,0) .done .done)) (.branch (2,0) (.branch (0,0) .done .done) .done))))
def c15727 : Cut := ⟨15727,[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(6799241983428195,8159090380113834),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f15727 : AnnotatedLeaf := [⟨⟨21052673332247473,[0, 9, 8, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨35495527840195188,[0, 9, 2, 10, 1, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨4615610784017462,[0, 7, 8, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4378092236469116,[0, 8, 1, 3, 6, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6515689844998695,[0, 2, 10, 1, 3, 11, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t15727 : CornerProof.Search := (.branch (2,3) (.branch (1,1) (.branch (1,3) .done (.branch (0,0) (.branch (0,1) (.branch (2,0) (.branch (2,1) .done .done) .done) .done) .done)) .done) .done)
def c15778 : Cut := ⟨15778,[(61310060517579817,63668139768255964),(328952055469322472,339563412097365133),(5305678314021330,7074237752028440),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098),(-10878787173485114,-2719696793371279),(-6458161865649292,-2152720621883098),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]⟩
def f15778 : AnnotatedLeaf := [⟨⟨27390948418014765,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14326379229407667,[0, 9, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7886581890117288,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16622329883881458,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨5831354616506755,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t15778 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (2,0) (.branch (2,3) (.branch (1,3) .done .done) .done) (.branch (1,3) .done (.branch (1,1) .done .done))) .done))
def c16090 : Cut := ⟨16090,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f16090 : AnnotatedLeaf := [⟨⟨43756685749155,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨20705119935484294,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3043590130137023,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨48180794969605549,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨84332316951912,[6, 2, 7, 10, 1, 11, 5, 4, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t16090 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (2,3) (.branch (2,0) (.branch (1,3) .done (.branch (1,0) .done (.branch (1,1) .done .done))) .done) .done) .done))
def c17295 : Cut := ⟨17295,[(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12238635570170752,12918559768513571),(7534522176590839,8610882487532388),(12238635570170752,12918559768513571),(8610882487532388,10763603109415485),(0,4079545190056917),(0,3229080932824645)]⟩
def f17295 : AnnotatedLeaf := [⟨⟨5105640974778212,[0, 9, 2, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20397842884128756,[0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22174513587421434,[0, 9, 2, 8, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 8 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5673796297303386,[0, 9, 2, 8, 5, 3, 1, 6, 4]⟩,(.rotate 8 .terminal)⟩,⟨⟨18705800294296145,[0, 2, 8, 5, 3, 1, 11, 6, 4, 12]⟩,(.cut 3 8 true (.side 3 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t17295 : CornerProof.Search := (.branch (1,0) (.branch (0,3) (.branch (0,0) .done (.branch (0,1) .done (.branch (2,0) (.branch (2,3) .done (.branch (1,1) .done .done)) .done))) .done) .done)
def cuts : List Cut := [c15233,c15510,c15657,c15703,c15727,c15778,c16090,c17295]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15233,t15233,c15233.box),(f15510,t15510,c15510.box),(f15657,t15657,c15657.box),(f15703,t15703,c15703.box),(f15727,t15727,c15727.box),(f15778,t15778,c15778.box),(f16090,t16090,c16090.box),(f17295,t17295,c17295.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15233 : FifthStrict.CornerKernel.rawCheck f15233 t15233 c15233.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15233 : StrictCut c15233 := physical c15233 f15233 t15233 check15233
theorem check15510 : FifthStrict.CornerKernel.rawCheck f15510 t15510 c15510.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15510 : StrictCut c15510 := physical c15510 f15510 t15510 check15510
theorem check15657 : FifthStrict.CornerKernel.rawCheck f15657 t15657 c15657.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15657 : StrictCut c15657 := physical c15657 f15657 t15657 check15657
theorem check15703 : FifthStrict.CornerKernel.rawCheck f15703 t15703 c15703.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15703 : StrictCut c15703 := physical c15703 f15703 t15703 check15703
theorem check15727 : FifthStrict.CornerKernel.rawCheck f15727 t15727 c15727.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15727 : StrictCut c15727 := physical c15727 f15727 t15727 check15727
theorem check15778 : FifthStrict.CornerKernel.rawCheck f15778 t15778 c15778.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15778 : StrictCut c15778 := physical c15778 f15778 t15778 check15778
theorem check16090 : FifthStrict.CornerKernel.rawCheck f16090 t16090 c16090.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16090 : StrictCut c16090 := physical c16090 f16090 t16090 check16090
theorem check17295 : FifthStrict.CornerKernel.rawCheck f17295 t17295 c17295.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17295 : StrictCut c17295 := physical c17295 f17295 t17295 check17295
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15233
  · exact area15510
  · exact area15657
  · exact area15703
  · exact area15727
  · exact area15778
  · exact area16090
  · exact area17295
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0998
