import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0517
def c7081 : Cut := ⟨7081,[(16506554754733027,18864634005409174),(431528502873734856,438602740625763297),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f7081 : AnnotatedLeaf := [⟨⟨9374318861306179,[2, 10, 1, 8, 12, 0]⟩,(.cut 1 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2022591164291656,[8, 5, 2, 6, 10, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨21681562160113903,[2, 6, 1, 4, 12, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨38979121852216196,[8, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t7081 : CornerProof.Search := (.branch (1,3) .done (.branch (1,1) .done (.branch (0,1) .done .done)))
def c7123 : Cut := ⟨7123,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8684091561923042),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7123 : AnnotatedLeaf := [⟨⟨14034977310311970,[2, 1, 11, 6, 4, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8240716141776089,[4, 9, 2, 1, 6]⟩,.terminal⟩,⟨⟨41381076217106401,[8, 5, 10, 1, 6, 4, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨8400824368733475,[9, 8, 5, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t7123 : CornerProof.Search := (.branch (1,1) (.branch (1,0) (.branch (1,3) .done .done) .done) .done)
def c7310 : Cut := ⟨7310,[(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7310 : AnnotatedLeaf := [⟨⟨1260050898757321,[0, 2, 7, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨33958415673039288,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18559050805991650,[0, 2, 7, 10, 1, 5]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18280076660139675,[0, 6, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t7310 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)
def c7578 : Cut := ⟨7578,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f7578 : AnnotatedLeaf := [⟨⟨7755003274497148,[0, 6, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨12179909663685045,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨814430307280903,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨51308250792464839,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩]
def t7578 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (0,3) .done .done)))
def c7914 : Cut := ⟨7914,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]⟩
def f7914 : AnnotatedLeaf := [⟨⟨32245737695709440,[0, 9, 7, 8, 11, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1967569500661339,[7, 8, 1, 5, 0, 9, 2]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10560856901417239,[0, 9, 7, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨27283429940139916,[0, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t7914 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done))
def c7916 : Cut := ⟨7916,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]⟩
def f7916 : AnnotatedLeaf := [⟨⟨10996127716167641,[0, 9, 7, 8, 11, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨19402380191866246,[0, 6, 7, 8, 11, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23988216345651898,[7, 2, 10, 1, 5, 0, 9, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17670869784242149,[0, 9, 7, 8, 11, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t7916 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done (.branch (0,1) .done .done)) .done)
def c7936 : Cut := ⟨7936,[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f7936 : AnnotatedLeaf := [⟨⟨13429678329670712,[0, 6, 2, 10, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1440251522561306,[0, 2, 10, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨30039517910926663,[0, 9, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨27148146274769253,[0, 9, 2, 10, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t7936 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done .done) .done))
def c8073 : Cut := ⟨8073,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(3537118876014220,7074237752028440),(-14278408165199213,-13598483966856393),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f8073 : AnnotatedLeaf := [⟨⟨5416874723914575,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15327714326358430,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14173210797274480,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37139794190380449,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal)))⟩]
def t8073 : CornerProof.Search := (.branch (1,3) (.branch (2,1) (.branch (2,3) .done .done) .done) .done)
def cuts : List Cut := [c7081,c7123,c7310,c7578,c7914,c7916,c7936,c8073]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7081,t7081,c7081.box),(f7123,t7123,c7123.box),(f7310,t7310,c7310.box),(f7578,t7578,c7578.box),(f7914,t7914,c7914.box),(f7916,t7916,c7916.box),(f7936,t7936,c7936.box),(f8073,t8073,c8073.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7081 : FifthStrict.CornerKernel.rawCheck f7081 t7081 c7081.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7081 : StrictCut c7081 := physical c7081 f7081 t7081 check7081
theorem check7123 : FifthStrict.CornerKernel.rawCheck f7123 t7123 c7123.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7123 : StrictCut c7123 := physical c7123 f7123 t7123 check7123
theorem check7310 : FifthStrict.CornerKernel.rawCheck f7310 t7310 c7310.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7310 : StrictCut c7310 := physical c7310 f7310 t7310 check7310
theorem check7578 : FifthStrict.CornerKernel.rawCheck f7578 t7578 c7578.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7578 : StrictCut c7578 := physical c7578 f7578 t7578 check7578
theorem check7914 : FifthStrict.CornerKernel.rawCheck f7914 t7914 c7914.box = true := check_of_batch batchCheckOK 4 rfl
theorem area7914 : StrictCut c7914 := physical c7914 f7914 t7914 check7914
theorem check7916 : FifthStrict.CornerKernel.rawCheck f7916 t7916 c7916.box = true := check_of_batch batchCheckOK 5 rfl
theorem area7916 : StrictCut c7916 := physical c7916 f7916 t7916 check7916
theorem check7936 : FifthStrict.CornerKernel.rawCheck f7936 t7936 c7936.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7936 : StrictCut c7936 := physical c7936 f7936 t7936 check7936
theorem check8073 : FifthStrict.CornerKernel.rawCheck f8073 t8073 c8073.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8073 : StrictCut c8073 := physical c8073 f8073 t8073 check8073
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7081
  · exact area7123
  · exact area7310
  · exact area7578
  · exact area7914
  · exact area7916
  · exact area7936
  · exact area8073
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0517
