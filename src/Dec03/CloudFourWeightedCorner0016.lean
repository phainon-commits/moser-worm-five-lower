import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0016
def c18488 : Cut := ⟨18488,[(56593902016227524,58951981266903670),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f18488 : AnnotatedLeaf := [⟨⟨48766365170889653,[0, 2, 7, 10, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23291228867038282,[0, 9, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18488 : CornerProof.Search := (.branch (0,0) .done .done)
def c18916 : Cut := ⟨18916,[(70742377520284405,75458536021636699),(349290489006404238,350174768725407793),(0,1768559438007110),(10878787173485113,12238635570170752),(-9682733434239044,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(2719696793371278,4079545190056917),(-4305441243766195,-3229080932824647)]⟩
def f18916 : AnnotatedLeaf := [⟨⟨40802626603149937,[0, 2, 7, 10, 11, 1, 8, 12]⟩,.terminal⟩,⟨⟨31254967434777998,[0, 6, 2, 7, 10, 11, 1, 3, 8, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩]
def t18916 : CornerProof.Search := (.branch (2,1) .done .done)
def c19092 : Cut := ⟨19092,[(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-1359848396685640,-679924198342820),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(9687242798473936,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f19092 : AnnotatedLeaf := [⟨⟨39201612067714473,[4, 0, 9, 2, 8, 5, 1, 11, 6]⟩,.terminal⟩,⟨⟨32855981970213462,[0, 9, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t19092 : CornerProof.Search := (.branch (2,3) .done .done)
def c19132 : Cut := ⟨19132,[(16506554754733027,17096074567402063),(127336279536511924,130873398412526144),(0,7074237752028440),(0,2719696793371278),(6458161865649291,6996342021120065),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f19132 : AnnotatedLeaf := [⟨⟨21115173402132318,[0, 2, 10, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨50942420635795617,[0, 2, 5, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t19132 : CornerProof.Search := (.branch (2,0) .done .done)
def c19160 : Cut := ⟨19160,[(0,9432317002704587),(127336279536511924,130873398412526144),(0,7074237752028440),(1359848396685639,2719696793371278),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(8610882487532388,12916323731298582),(0,5439393586742556),(4305441243766194,8610882487532388)]⟩
def f19160 : AnnotatedLeaf := [⟨⟨42438431193505258,[0, 2, 1, 11, 4, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨29619162844422677,[0, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t19160 : CornerProof.Search := (.branch (2,0) .done .done)
def c19166 : Cut := ⟨19166,[(2358079250676146,3537118876014219),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(8159090380113834,10878787173485113),(8610882487532388,12179181029474044),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(5381801554707742,5919981710178516)]⟩
def f19166 : AnnotatedLeaf := [⟨⟨47096809956408471,[0, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨24960784081519464,[0, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t19166 : CornerProof.Search := (.branch (0,1) .done .done)
def c19215 : Cut := ⟨19215,[(66026219018932111,75458536021636699),(205152894808824767,212227132560853208),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19215 : AnnotatedLeaf := [⟨⟨24262707404302587,[0, 2, 8, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨47794886633625348,[0, 2, 8, 1, 11, 3, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t19215 : CornerProof.Search := (.branch (2,1) .done .done)
def c19217 : Cut := ⟨19217,[(66026219018932111,75458536021636699),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f19217 : AnnotatedLeaf := [⟨⟨32710019801887226,[0, 9, 2, 8, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨39347574236040709,[0, 9, 7, 2, 8, 1, 11, 3, 6, 12]⟩,(.cut 3 8 true (.side 8 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t19217 : CornerProof.Search := (.branch (0,0) .done .done)
def cuts : List Cut := [c18488,c18916,c19092,c19132,c19160,c19166,c19215,c19217]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18488,t18488,c18488.box),(f18916,t18916,c18916.box),(f19092,t19092,c19092.box),(f19132,t19132,c19132.box),(f19160,t19160,c19160.box),(f19166,t19166,c19166.box),(f19215,t19215,c19215.box),(f19217,t19217,c19217.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18488 : FifthStrict.CornerKernel.rawCheck f18488 t18488 c18488.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18488 : StrictCut c18488 := physical c18488 f18488 t18488 check18488
theorem check18916 : FifthStrict.CornerKernel.rawCheck f18916 t18916 c18916.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18916 : StrictCut c18916 := physical c18916 f18916 t18916 check18916
theorem check19092 : FifthStrict.CornerKernel.rawCheck f19092 t19092 c19092.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19092 : StrictCut c19092 := physical c19092 f19092 t19092 check19092
theorem check19132 : FifthStrict.CornerKernel.rawCheck f19132 t19132 c19132.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19132 : StrictCut c19132 := physical c19132 f19132 t19132 check19132
theorem check19160 : FifthStrict.CornerKernel.rawCheck f19160 t19160 c19160.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19160 : StrictCut c19160 := physical c19160 f19160 t19160 check19160
theorem check19166 : FifthStrict.CornerKernel.rawCheck f19166 t19166 c19166.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19166 : StrictCut c19166 := physical c19166 f19166 t19166 check19166
theorem check19215 : FifthStrict.CornerKernel.rawCheck f19215 t19215 c19215.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19215 : StrictCut c19215 := physical c19215 f19215 t19215 check19215
theorem check19217 : FifthStrict.CornerKernel.rawCheck f19217 t19217 c19217.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19217 : StrictCut c19217 := physical c19217 f19217 t19217 check19217
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18488
  · exact area18916
  · exact area19092
  · exact area19132
  · exact area19160
  · exact area19166
  · exact area19215
  · exact area19217
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0016
