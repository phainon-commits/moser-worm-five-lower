import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0341
def c20781 : Cut := ⟨20781,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(0,7074237752028440),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,2152720621883097)]⟩
def f20781 : AnnotatedLeaf := [⟨⟨26363995143365258,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20826592486612205,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13835537468290835,[0, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11031468939659637,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t20781 : CornerProof.Search := (.branch (2,1) (.branch (2,0) .done .done) .done)
def c20914 : Cut := ⟨20914,[(14148475504056880,18864634005409174),(382008838609535774,396157314113592655),(0,7074237752028440),(5439393586742556,8159090380113834),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,12916323731298582),(0,1359848396685639),(0,4305441243766194)]⟩
def f20914 : AnnotatedLeaf := [⟨⟨13651438241675174,[0, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24001254518787753,[0, 6, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22257430981539735,[0, 2, 10, 1, 11, 8, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12147470295925272,[0, 9, 6, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t20914 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done .done))
def c20931 : Cut := ⟨20931,[(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(13598483966856391,16318180760227669),(-9687242798473938,-8610882487532389),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f20931 : AnnotatedLeaf := [⟨⟨40333698078671555,[0, 9, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1021663479955921,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18931741814738515,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11770490664561943,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩]
def t20931 : CornerProof.Search := (.branch (1,1) .done (.branch (2,0) .done .done))
def c20946 : Cut := ⟨20946,[(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(11558711371827932,11898673470999342),(-10763603109415486,-9687242798473938),(4079545190056917,4759469388399736),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f20946 : AnnotatedLeaf := [⟨⟨3387011359730411,[0, 6, 2, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16599363598852732,[0, 9, 6, 2, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29929791789348129,[0, 9, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22141427289996662,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t20946 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def c20951 : Cut := ⟨20951,[(0,4716158501352293),(438602740625763297,452751216129820178),(215764251436867428,219301370312881648),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388)]⟩
def f20951 : AnnotatedLeaf := [⟨⟨14777372650453904,[0, 2, 6, 12, 1, 7, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23651697990019333,[0, 2, 5, 6, 9, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4132577237397026,[0, 2, 6, 12, 1, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29495946160057671,[0, 2, 6, 12, 1, 7, 8]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t20951 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) .done .done))
def c21021 : Cut := ⟨21021,[(61310060517579817,66026219018932111),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f21021 : AnnotatedLeaf := [⟨⟨17722776742666877,[2, 1, 11, 7, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3892593455678973,[5, 6, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31545628097403827,[4, 0, 9, 5, 6, 10, 1, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18896595742178257,[5, 6, 10, 1, 11, 7, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t21021 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done .done) .done)
def c21100 : Cut := ⟨21100,[(66026219018932111,75458536021636699),(83122293586334172,84890853024341283),(0,14148475504056880),(0,10878787173485113),(-8610882487532389,0),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,10878787173485113),(-4305441243766195,0)]⟩
def f21100 : AnnotatedLeaf := [⟨⟨8536754670280996,[0, 2, 1, 7]⟩,.terminal⟩,⟨⟨8536754670280996,[0, 8, 5, 1, 3, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨46447330027084947,[0, 2, 1, 3, 7, 4]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8536754670280996,[0, 8, 5, 1, 7, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t21100 : CornerProof.Search := (.branch (1,1) (.branch (0,3) .done .done) .done)
def c21114 : Cut := ⟨21114,[(56593902016227524,58951981266903670),(7074237752028440,14148475504056880),(222838489188895868,226375608064910089),(-13598483966856393,-10878787173485114),(-6398654542764950,-4305441243766195),(-16318180760227671,-10878787173485114),(-8539928815835122,-4477796523521454),(-8159090380113836,-5439393586742557),(2152720621883097,3927482589790634)]⟩
def f21114 : AnnotatedLeaf := [⟨⟨15774372546374563,[11, 0, 2, 1, 7, 10]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10935452544860599,[5, 6, 1, 4, 11]⟩,.terminal⟩,⟨⟨7421016189771167,[5, 6, 12, 1, 7, 4, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨37926752756921606,[11, 2, 1, 4]⟩,.terminal⟩]
def t21114 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) .done .done))
def cuts : List Cut := [c20781,c20914,c20931,c20946,c20951,c21021,c21100,c21114]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20781,t20781,c20781.box),(f20914,t20914,c20914.box),(f20931,t20931,c20931.box),(f20946,t20946,c20946.box),(f20951,t20951,c20951.box),(f21021,t21021,c21021.box),(f21100,t21100,c21100.box),(f21114,t21114,c21114.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20781 : FifthStrict.CornerKernel.rawCheck f20781 t20781 c20781.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20781 : StrictCut c20781 := physical c20781 f20781 t20781 check20781
theorem check20914 : FifthStrict.CornerKernel.rawCheck f20914 t20914 c20914.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20914 : StrictCut c20914 := physical c20914 f20914 t20914 check20914
theorem check20931 : FifthStrict.CornerKernel.rawCheck f20931 t20931 c20931.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20931 : StrictCut c20931 := physical c20931 f20931 t20931 check20931
theorem check20946 : FifthStrict.CornerKernel.rawCheck f20946 t20946 c20946.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20946 : StrictCut c20946 := physical c20946 f20946 t20946 check20946
theorem check20951 : FifthStrict.CornerKernel.rawCheck f20951 t20951 c20951.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20951 : StrictCut c20951 := physical c20951 f20951 t20951 check20951
theorem check21021 : FifthStrict.CornerKernel.rawCheck f21021 t21021 c21021.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21021 : StrictCut c21021 := physical c21021 f21021 t21021 check21021
theorem check21100 : FifthStrict.CornerKernel.rawCheck f21100 t21100 c21100.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21100 : StrictCut c21100 := physical c21100 f21100 t21100 check21100
theorem check21114 : FifthStrict.CornerKernel.rawCheck f21114 t21114 c21114.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21114 : StrictCut c21114 := physical c21114 f21114 t21114 check21114
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20781
  · exact area20914
  · exact area20931
  · exact area20946
  · exact area20951
  · exact area21021
  · exact area21100
  · exact area21114
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0341
