import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0456
def c17607 : Cut := ⟨17607,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8620982800488684),(-5439393586742557,-2719696793371279),(-4305441243766195,-2262346883724579)]⟩
def f17607 : AnnotatedLeaf := [⟨⟨36466646486339340,[4, 9, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨35590947551588595,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 1 6 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) .terminal)⟩]
def t17607 : CornerProof.Search := (.branch (2,1) (.branch (2,3) (.branch (2,0) .done .done) .done) .done)
def c18121 : Cut := ⟨18121,[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f18121 : AnnotatedLeaf := [⟨⟨38547879850041319,[4, 7, 12, 0, 9, 2, 3, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨33509714187886616,[4, 7, 12, 0, 9, 2, 3, 1, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩]
def t18121 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,1) .done .done) .done))
def c18264 : Cut := ⟨18264,[(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(8159090380113834,9518938776799473),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f18264 : AnnotatedLeaf := [⟨⟨36567308999655286,[2, 10, 1, 3, 4, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨35490285038272649,[0, 2, 10, 3, 5, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t18264 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done .done) .done))
def c18518 : Cut := ⟨18518,[(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6409136760969647,-4305441243766195),(5439393586742556,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f18518 : AnnotatedLeaf := [⟨⟨20939432136033216,[0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨51118161901894719,[0, 9, 7, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t18518 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) (.branch (2,3) .done .done) .done))
def c18533 : Cut := ⟨18533,[(66026219018932111,70742377520284405),(321877817717294032,325414936593308252),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-15069044353181680,-12916323731298583),(0,2719696793371278),(-2152720621883098,0)]⟩
def f18533 : AnnotatedLeaf := [⟨⟨20321328723674522,[0, 9, 6, 7, 8, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨51736265314253413,[0, 6, 7, 1, 5, 12]⟩,.terminal⟩]
def t18533 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c18922 : Cut := ⟨18922,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f18922 : AnnotatedLeaf := [⟨⟨53499847402330777,[0, 9, 6, 2, 7, 10, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨18557746635597158,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t18922 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) .done .done)))
def c19002 : Cut := ⟨19002,[(61310060517579817,66026219018932111),(84890853024341283,99039328528398163),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(2719696793371278,10878787173485113),(-12447518465639705,-5058808433464313),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f19002 : AnnotatedLeaf := [⟨⟨22264443748449264,[2, 10, 1, 3, 4, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨49793150289478671,[2, 10, 1, 3, 4, 0]⟩,(.rotate 4 .terminal)⟩]
def t19002 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (0,3) .done .done)) .done)
def c19011 : Cut := ⟨19011,[(62489100142917890,63668139768255964),(90196531338362613,91965090776369723),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(4759469388399736,5439393586742556),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f19011 : AnnotatedLeaf := [⟨⟨19838790001167955,[0, 9, 8, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨52218804036759980,[0, 9, 8, 2, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t19011 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) .done (.branch (1,0) .done .done)))
def cuts : List Cut := [c17607,c18121,c18264,c18518,c18533,c18922,c19002,c19011]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17607,t17607,c17607.box),(f18121,t18121,c18121.box),(f18264,t18264,c18264.box),(f18518,t18518,c18518.box),(f18533,t18533,c18533.box),(f18922,t18922,c18922.box),(f19002,t19002,c19002.box),(f19011,t19011,c19011.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17607 : FifthStrict.CornerKernel.rawCheck f17607 t17607 c17607.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17607 : StrictCut c17607 := physical c17607 f17607 t17607 check17607
theorem check18121 : FifthStrict.CornerKernel.rawCheck f18121 t18121 c18121.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18121 : StrictCut c18121 := physical c18121 f18121 t18121 check18121
theorem check18264 : FifthStrict.CornerKernel.rawCheck f18264 t18264 c18264.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18264 : StrictCut c18264 := physical c18264 f18264 t18264 check18264
theorem check18518 : FifthStrict.CornerKernel.rawCheck f18518 t18518 c18518.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18518 : StrictCut c18518 := physical c18518 f18518 t18518 check18518
theorem check18533 : FifthStrict.CornerKernel.rawCheck f18533 t18533 c18533.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18533 : StrictCut c18533 := physical c18533 f18533 t18533 check18533
theorem check18922 : FifthStrict.CornerKernel.rawCheck f18922 t18922 c18922.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18922 : StrictCut c18922 := physical c18922 f18922 t18922 check18922
theorem check19002 : FifthStrict.CornerKernel.rawCheck f19002 t19002 c19002.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19002 : StrictCut c19002 := physical c19002 f19002 t19002 check19002
theorem check19011 : FifthStrict.CornerKernel.rawCheck f19011 t19011 c19011.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19011 : StrictCut c19011 := physical c19011 f19011 t19011 check19011
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17607
  · exact area18121
  · exact area18264
  · exact area18518
  · exact area18533
  · exact area18922
  · exact area19002
  · exact area19011
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0456
