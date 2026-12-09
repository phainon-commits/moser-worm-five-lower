import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0231
def c6888 : Cut := ⟨6888,[(4716158501352293,9432317002704587),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f6888 : AnnotatedLeaf := [⟨⟨10887969760923742,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨61169624277004193,[9, 2, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩]
def t6888 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
def c6925 : Cut := ⟨6925,[(66026219018932111,75458536021636699),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-9149062643003164,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6925 : AnnotatedLeaf := [⟨⟨15745536754565247,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨56312057283362688,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t6925 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c7293 : Cut := ⟨7293,[(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(15069044353181679,17221764975064777),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f7293 : AnnotatedLeaf := [⟨⟨15419455028668570,[5, 0, 10, 1, 11, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨56638139009259365,[5, 12, 0, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t7293 : CornerProof.Search := (.branch (1,1) (.branch (2,3) .done .done) .done)
def c7675 : Cut := ⟨7675,[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f7675 : AnnotatedLeaf := [⟨⟨28931203918099854,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨43126390119828081,[6, 2, 10, 1, 11, 5, 0, 9]⟩,(.rotate 4 .terminal)⟩]
def t7675 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done .done) .done)
def c7740 : Cut := ⟨7740,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(-4079545190056918,-2719696793371279),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f7740 : AnnotatedLeaf := [⟨⟨55812449269750041,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨16245144768177894,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩]
def t7740 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done .done) .done)
def c8127 : Cut := ⟨8127,[(9432317002704587,14148475504056880),(113187804032455044,127336279536511924),(3537118876014220,7074237752028440),(-16318180760227671,-11798136148745837),(12916323731298582,14336865699010414),(-21253906896739859,-16318180760227671),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f8127 : AnnotatedLeaf := [⟨⟨60649733635936937,[9, 2, 10, 1, 11, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11407860401990998,[9, 2, 10, 1, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t8127 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done .done))
def c8138 : Cut := ⟨8138,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f8138 : AnnotatedLeaf := [⟨⟨43274999179756112,[2, 1, 11, 4, 7, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨28782594858171823,[2, 10, 1, 4, 7, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t8138 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done .done))
def c8247 : Cut := ⟨8247,[(0,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(10878787173485113,13598483966856391),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f8247 : AnnotatedLeaf := [⟨⟨39932015799229398,[0, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨32125578238698537,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t8247 : CornerProof.Search := (.branch (0,1) (.branch (2,3) .done .done) .done)
def cuts : List Cut := [c6888,c6925,c7293,c7675,c7740,c8127,c8138,c8247]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6888,t6888,c6888.box),(f6925,t6925,c6925.box),(f7293,t7293,c7293.box),(f7675,t7675,c7675.box),(f7740,t7740,c7740.box),(f8127,t8127,c8127.box),(f8138,t8138,c8138.box),(f8247,t8247,c8247.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6888 : FifthStrict.CornerKernel.rawCheck f6888 t6888 c6888.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6888 : StrictCut c6888 := physical c6888 f6888 t6888 check6888
theorem check6925 : FifthStrict.CornerKernel.rawCheck f6925 t6925 c6925.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6925 : StrictCut c6925 := physical c6925 f6925 t6925 check6925
theorem check7293 : FifthStrict.CornerKernel.rawCheck f7293 t7293 c7293.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7293 : StrictCut c7293 := physical c7293 f7293 t7293 check7293
theorem check7675 : FifthStrict.CornerKernel.rawCheck f7675 t7675 c7675.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7675 : StrictCut c7675 := physical c7675 f7675 t7675 check7675
theorem check7740 : FifthStrict.CornerKernel.rawCheck f7740 t7740 c7740.box = true := check_of_batch batchCheckOK 4 rfl
theorem area7740 : StrictCut c7740 := physical c7740 f7740 t7740 check7740
theorem check8127 : FifthStrict.CornerKernel.rawCheck f8127 t8127 c8127.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8127 : StrictCut c8127 := physical c8127 f8127 t8127 check8127
theorem check8138 : FifthStrict.CornerKernel.rawCheck f8138 t8138 c8138.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8138 : StrictCut c8138 := physical c8138 f8138 t8138 check8138
theorem check8247 : FifthStrict.CornerKernel.rawCheck f8247 t8247 c8247.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8247 : StrictCut c8247 := physical c8247 f8247 t8247 check8247
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6888
  · exact area6925
  · exact area7293
  · exact area7675
  · exact area7740
  · exact area8127
  · exact area8138
  · exact area8247
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0231
