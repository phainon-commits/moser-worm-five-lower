import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0082
def c33961 : Cut := ⟨33961,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-12916323731298583,-10763603109415486),(10878787173485113,16318180760227669),(-12916323731298583,-9076713936285321),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]⟩
def f33961 : AnnotatedLeaf := [⟨⟨14133083652537015,[0, 6, 2, 7, 10, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8304773613493550,[0, 6, 2, 7, 3, 1, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨49619736771897370,[0, 6, 2, 7, 10, 3, 1, 8, 5]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t33961 : CornerProof.Search := (.branch (1,0) .done .done)
def c33985 : Cut := ⟨33985,[(67205258644270184,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8879972565267777,-8610882487532389),(12238635570170752,12918559768513571),(-9687242798473938,-9552697759606245),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f33985 : AnnotatedLeaf := [⟨⟨16285233722390520,[2, 7, 10, 3, 1, 5, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨32446138263221682,[0, 9, 6, 2, 7, 3, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23326222052315733,[0, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t33985 : CornerProof.Search := (.branch (0,0) .done .done)
def c34088 : Cut := ⟨34088,[(60131020892241743,60720540704910780),(84448713164839505,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5650891632443131,-5381801554707744),(0,1359848396685639),(-7534522176590841,-7265432098855454),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f34088 : AnnotatedLeaf := [⟨⟨36393137652357488,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9334119082513924,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26330337303056523,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t34088 : CornerProof.Search := (.branch (2,3) .done .done)
def c34165 : Cut := ⟨34165,[(0,1179039625338073),(118493482346476374,120262041784483484),(7074237752028440,10611356628042660),(-11898673470999344,-11558711371827934),(9687242798473936,10225422953944710),(-4759469388399738,-4419507289228328),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f34165 : AnnotatedLeaf := [⟨⟨37813339326296932,[0, 9, 2, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29123100107371189,[0, 9, 5, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5121154604259813,[0, 9, 5, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t34165 : CornerProof.Search := (.branch (1,1) .done .done)
def c34179 : Cut := ⟨34179,[(0,4716158501352293),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-21757574346970227,-20397725950284588),(6458161865649291,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-12238635570170754,-10878787173485114),(3229080932824645,4305441243766194)]⟩
def f34179 : AnnotatedLeaf := [⟨⟨5628449583010393,[9, 8, 5, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15370293158675441,[4, 12, 2, 5, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨51058851296242100,[9, 8, 1, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t34179 : CornerProof.Search := (.branch (1,3) .done .done)
def c34182 : Cut := ⟨34182,[(0,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(8610882487532388,9149062643003162),(-10878787173485114,-9518938776799475),(8610882487532388,10763603109415485),(-5779355685913967,-5439393586742557),(1614540466412322,2152720621883097)]⟩
def f34182 : AnnotatedLeaf := [⟨⟨21476712148039269,[4, 7, 12, 0, 9, 8, 10, 1, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨29223991000325742,[9, 8, 5, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨21356890889562924,[4, 7, 12, 0, 9, 2, 5, 10, 1, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩]
def t34182 : CornerProof.Search := (.branch (1,1) .done .done)
def c34246 : Cut := ⟨34246,[(14148475504056880,18864634005409174),(134410517288540364,137947636164554584),(0,14148475504056880),(-10878787173485114,-5439393586742557),(4305441243766194,6458161865649291),(-21516855866023363,-10878787173485114),(2152720621883097,4305441243766194),(0,10878787173485113),(0,7426541710197184)]⟩
def f34246 : AnnotatedLeaf := [⟨⟨22265842674579916,[0, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨27586418188670324,[2, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22205333174677694,[0, 2, 5, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t34246 : CornerProof.Search := (.branch (1,0) .done .done)
def c34332 : Cut := ⟨34332,[(0,2358079250676146),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(0,679924198342819),(8610882487532388,9687242798473936),(-4079545190056918,-3399620991714099),(9687242798473936,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]⟩
def f34332 : AnnotatedLeaf := [⟨⟨23694968983889704,[7, 0, 9, 2, 5, 1, 11, 4]⟩,.terminal⟩,⟨⟨25079595067447802,[0, 9, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨23283029986590429,[7, 12, 0, 9, 2, 3, 10, 1, 6, 4]⟩,(.cut 0 5 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t34332 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c33961,c33985,c34088,c34165,c34179,c34182,c34246,c34332]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33961,t33961,c33961.box),(f33985,t33985,c33985.box),(f34088,t34088,c34088.box),(f34165,t34165,c34165.box),(f34179,t34179,c34179.box),(f34182,t34182,c34182.box),(f34246,t34246,c34246.box),(f34332,t34332,c34332.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33961 : FifthStrict.CornerKernel.rawCheck f33961 t33961 c33961.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33961 : StrictCut c33961 := physical c33961 f33961 t33961 check33961
theorem check33985 : FifthStrict.CornerKernel.rawCheck f33985 t33985 c33985.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33985 : StrictCut c33985 := physical c33985 f33985 t33985 check33985
theorem check34088 : FifthStrict.CornerKernel.rawCheck f34088 t34088 c34088.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34088 : StrictCut c34088 := physical c34088 f34088 t34088 check34088
theorem check34165 : FifthStrict.CornerKernel.rawCheck f34165 t34165 c34165.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34165 : StrictCut c34165 := physical c34165 f34165 t34165 check34165
theorem check34179 : FifthStrict.CornerKernel.rawCheck f34179 t34179 c34179.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34179 : StrictCut c34179 := physical c34179 f34179 t34179 check34179
theorem check34182 : FifthStrict.CornerKernel.rawCheck f34182 t34182 c34182.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34182 : StrictCut c34182 := physical c34182 f34182 t34182 check34182
theorem check34246 : FifthStrict.CornerKernel.rawCheck f34246 t34246 c34246.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34246 : StrictCut c34246 := physical c34246 f34246 t34246 check34246
theorem check34332 : FifthStrict.CornerKernel.rawCheck f34332 t34332 c34332.box = true := check_of_batch batchCheckOK 7 rfl
theorem area34332 : StrictCut c34332 := physical c34332 f34332 t34332 check34332
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33961
  · exact area33985
  · exact area34088
  · exact area34165
  · exact area34179
  · exact area34182
  · exact area34246
  · exact area34332
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0082
