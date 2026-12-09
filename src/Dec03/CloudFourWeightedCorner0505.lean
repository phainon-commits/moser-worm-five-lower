import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0505
def c32019 : Cut := ⟨32019,[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744)]⟩
def f32019 : AnnotatedLeaf := [⟨⟨24308992014565782,[0, 9, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19177346395953644,[0, 9, 6, 2, 7, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28571255627408509,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 4 .terminal)⟩]
def t32019 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done (.branch (2,3) .done .done)))
def c32044 : Cut := ⟨32044,[(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(14278408165199210,14958332363542030),(-9149062643003164,-8610882487532389),(11558711371827932,11898673470999342),(-9687242798473938,-9149062643003164),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f32044 : AnnotatedLeaf := [⟨⟨10920544178021578,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21082043316924269,[0, 9, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨40055006542982088,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t32044 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)
def c32051 : Cut := ⟨32051,[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(13598483966856391,14278408165199210),(-9687242798473938,-9149062643003164),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f32051 : AnnotatedLeaf := [⟨⟨13624561623763279,[0, 9, 2, 7, 10, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨19812096789671859,[0, 9, 6, 2, 7, 3, 8, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨38620935624492796,[0, 6, 2, 7, 10, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t32051 : CornerProof.Search := (.branch (0,0) (.branch (1,3) (.branch (2,3) .done .done) .done) .done)
def c32084 : Cut := ⟨32084,[(56593902016227524,58951981266903670),(14148475504056880,28296951008113761),(0,14148475504056880),(-24477271140341506,-21757574346970227),(-10763603109415486,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,4259144239596826)]⟩
def f32084 : AnnotatedLeaf := [⟨⟨4573614172444666,[4, 5, 6, 1, 12]⟩,.terminal⟩,⟨⟨6370843049654882,[4, 0, 2, 10, 1, 7, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨61113136815828386,[4, 0, 2, 1, 11, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t32084 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (2,0) .done .done)) .done)
def c32136 : Cut := ⟨32136,[(70742377520284405,75458536021636699),(346637649849393573,367860363105478894),(10611356628042660,14148475504056880),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]⟩
def f32136 : AnnotatedLeaf := [⟨⟨19758845631404981,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23294395798296249,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29004352608226704,[0, 6, 2, 1, 11, 8, 4]⟩,(.rotate 3 .terminal)⟩]
def t32136 : CornerProof.Search := (.branch (1,1) (.branch (2,1) (.branch (1,0) .done .done) .done) .done)
def c32468 : Cut := ⟨32468,[(11790396253380733,14148475504056880),(120262041784483484,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f32468 : AnnotatedLeaf := [⟨⟨18591349109309677,[9, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14164402765209660,[9, 8, 5, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨39301842163408598,[9, 2, 5, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t32468 : CornerProof.Search := (.branch (1,3) .done (.branch (2,3) (.branch (2,0) .done .done) .done))
def c32635 : Cut := ⟨32635,[(66026219018932111,75458536021636699),(208690013684838987,210458573122846097),(3537118876014220,5305678314021330),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]⟩
def f32635 : AnnotatedLeaf := [⟨⟨32175766929406707,[0, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2403036093491902,[0, 2, 10, 3, 6]⟩,.terminal⟩,⟨⟨37478791015029326,[0, 7, 8, 10, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t32635 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (0,3) .done .done)) .done)
def c32661 : Cut := ⟨32661,[(1179039625338073,2358079250676146),(123799160660497704,124683440379501259),(5305678314021330,7074237752028440),(10878787173485113,12238635570170752),(6996342021120065,7534522176590839),(5439393586742556,6799241983428195),(8610882487532388,9149062643003162),(0,2719696793371278),(1076360310941548,2152720621883097)]⟩
def f32661 : AnnotatedLeaf := [⟨⟨28940338515180854,[0, 9, 8, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 9 .terminal)⟩,⟨⟨10016748701239296,[0, 9, 8, 2, 10, 1, 6, 4, 7]⟩,(.rotate 8 .terminal)⟩,⟨⟨33100506821507785,[0, 9, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 5 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩]
def t32661 : CornerProof.Search := (.branch (2,3) (.branch (2,0) (.branch (0,1) .done .done) .done) .done)
def cuts : List Cut := [c32019,c32044,c32051,c32084,c32136,c32468,c32635,c32661]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32019,t32019,c32019.box),(f32044,t32044,c32044.box),(f32051,t32051,c32051.box),(f32084,t32084,c32084.box),(f32136,t32136,c32136.box),(f32468,t32468,c32468.box),(f32635,t32635,c32635.box),(f32661,t32661,c32661.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32019 : FifthStrict.CornerKernel.rawCheck f32019 t32019 c32019.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32019 : StrictCut c32019 := physical c32019 f32019 t32019 check32019
theorem check32044 : FifthStrict.CornerKernel.rawCheck f32044 t32044 c32044.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32044 : StrictCut c32044 := physical c32044 f32044 t32044 check32044
theorem check32051 : FifthStrict.CornerKernel.rawCheck f32051 t32051 c32051.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32051 : StrictCut c32051 := physical c32051 f32051 t32051 check32051
theorem check32084 : FifthStrict.CornerKernel.rawCheck f32084 t32084 c32084.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32084 : StrictCut c32084 := physical c32084 f32084 t32084 check32084
theorem check32136 : FifthStrict.CornerKernel.rawCheck f32136 t32136 c32136.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32136 : StrictCut c32136 := physical c32136 f32136 t32136 check32136
theorem check32468 : FifthStrict.CornerKernel.rawCheck f32468 t32468 c32468.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32468 : StrictCut c32468 := physical c32468 f32468 t32468 check32468
theorem check32635 : FifthStrict.CornerKernel.rawCheck f32635 t32635 c32635.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32635 : StrictCut c32635 := physical c32635 f32635 t32635 check32635
theorem check32661 : FifthStrict.CornerKernel.rawCheck f32661 t32661 c32661.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32661 : StrictCut c32661 := physical c32661 f32661 t32661 check32661
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32019
  · exact area32044
  · exact area32051
  · exact area32084
  · exact area32136
  · exact area32468
  · exact area32635
  · exact area32661
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0505
