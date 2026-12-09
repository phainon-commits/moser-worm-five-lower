import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0738
def c15359 : Cut := ⟨15359,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,14148475504056880),(-15638256561884852,-14958332363542032),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,0),(-4305441243766195,0)]⟩
def f15359 : AnnotatedLeaf := [⟨⟨7643163555237011,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨8606482362610056,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14513897444561140,[0, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25058798478254517,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨16235252197265209,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t15359 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (1,3) (.branch (1,0) .done .done) .done)) .done)
def c15708 : Cut := ⟨15708,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f15708 : AnnotatedLeaf := [⟨⟨6859801383214288,[4, 0, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11851393340038518,[0, 6, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨47077924958047823,[4, 0, 6, 2, 7, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2135978400196354,[2, 7, 1, 11, 4, 12, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4132495956430951,[9, 2, 1, 4, 12]⟩,.terminal⟩]
def t15708 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done (.branch (1,3) .done .done)) .done))
def c15726 : Cut := ⟨15726,[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(15638256561884849,16318180760227669),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f15726 : AnnotatedLeaf := [⟨⟨5301818207088213,[0, 9, 7, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23412367866149166,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23152784922996372,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10519477683884392,[0, 8, 10, 1, 3, 11, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9671145357809791,[0, 9, 7, 8, 1, 3, 11, 6, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t15726 : CornerProof.Search := (.branch (2,3) (.branch (1,1) (.branch (1,3) .done (.branch (1,0) .done .done)) .done) .done)
def c15758 : Cut := ⟨15758,[(66026219018932111,70742377520284405),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f15758 : AnnotatedLeaf := [⟨⟨7719658960318953,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7112359935667900,[0, 8, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨19688655914319705,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35931021853441121,[0, 9, 8, 10, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨1605897374180255,[0, 9, 8, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩]
def t15758 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (2,0) (.branch (1,0) .done .done) .done)))
def c15784 : Cut := ⟨15784,[(0,2358079250676146),(313035020527258482,314803579965265592),(0,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,0),(0,6458161865649291)]⟩
def f15784 : AnnotatedLeaf := [⟨⟨40103370775464223,[2, 7, 10, 1, 11, 5]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨369959972806974,[2, 7, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9887444735445154,[2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9108062736686710,[2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12588755817524873,[9, 7, 10, 1, 4]⟩,.terminal⟩]
def t15784 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (1,3) .done (.branch (1,0) .done .done))) .done)
def c15900 : Cut := ⟨15900,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f15900 : AnnotatedLeaf := [⟨⟨7604473094809474,[0, 9, 6, 2, 10, 1, 11, 3, 8, 4, 5]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20036179818474248,[0, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20303550457900702,[0, 9, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5188247651362464,[0, 6, 2, 7, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18925143015381045,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t15900 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) (.branch (0,1) (.branch (0,3) .done .done) .done) .done))
def c16036 : Cut := ⟨16036,[(64847179393594037,66026219018932111),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(-4079545190056918,-3399620991714099),(-5381801554707744,-4843621399236970),(-8159090380113836,-5439393586742557),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f16036 : AnnotatedLeaf := [⟨⟨5378561490370388,[6, 2, 7, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨23820551582755278,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6845392321210292,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20617530275611427,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15395558367980548,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t16036 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (0,1) (.branch (2,3) .done .done) .done)))
def c16388 : Cut := ⟨16388,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-10763603109415486,-8610882487532389),(1359848396685639,5439393586742556),(-4305441243766195,0)]⟩
def f16388 : AnnotatedLeaf := [⟨⟨22697205084994430,[0, 6, 2, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨954308509641759,[0, 9, 6, 2, 1, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7650574967014188,[0, 6, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨34404044550324590,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6351460925952966,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t16388 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done)))
def cuts : List Cut := [c15359,c15708,c15726,c15758,c15784,c15900,c16036,c16388]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15359,t15359,c15359.box),(f15708,t15708,c15708.box),(f15726,t15726,c15726.box),(f15758,t15758,c15758.box),(f15784,t15784,c15784.box),(f15900,t15900,c15900.box),(f16036,t16036,c16036.box),(f16388,t16388,c16388.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15359 : FifthStrict.CornerKernel.rawCheck f15359 t15359 c15359.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15359 : StrictCut c15359 := physical c15359 f15359 t15359 check15359
theorem check15708 : FifthStrict.CornerKernel.rawCheck f15708 t15708 c15708.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15708 : StrictCut c15708 := physical c15708 f15708 t15708 check15708
theorem check15726 : FifthStrict.CornerKernel.rawCheck f15726 t15726 c15726.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15726 : StrictCut c15726 := physical c15726 f15726 t15726 check15726
theorem check15758 : FifthStrict.CornerKernel.rawCheck f15758 t15758 c15758.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15758 : StrictCut c15758 := physical c15758 f15758 t15758 check15758
theorem check15784 : FifthStrict.CornerKernel.rawCheck f15784 t15784 c15784.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15784 : StrictCut c15784 := physical c15784 f15784 t15784 check15784
theorem check15900 : FifthStrict.CornerKernel.rawCheck f15900 t15900 c15900.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15900 : StrictCut c15900 := physical c15900 f15900 t15900 check15900
theorem check16036 : FifthStrict.CornerKernel.rawCheck f16036 t16036 c16036.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16036 : StrictCut c16036 := physical c16036 f16036 t16036 check16036
theorem check16388 : FifthStrict.CornerKernel.rawCheck f16388 t16388 c16388.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16388 : StrictCut c16388 := physical c16388 f16388 t16388 check16388
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15359
  · exact area15708
  · exact area15726
  · exact area15758
  · exact area15784
  · exact area15900
  · exact area16036
  · exact area16388
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0738
