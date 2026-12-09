import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0245
def c26263 : Cut := ⟨26263,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]⟩
def f26263 : AnnotatedLeaf := [⟨⟨32829572429652997,[11, 5, 9, 1, 7]⟩,.terminal⟩,⟨⟨39228021608274938,[0, 5, 9, 1, 7, 10]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩]
def t26263 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def c26266 : Cut := ⟨26266,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(198078657056796327,212227132560853208),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]⟩
def f26266 : AnnotatedLeaf := [⟨⟨32829572429652997,[11, 5, 9, 1, 7]⟩,.terminal⟩,⟨⟨39228021608274938,[0, 5, 9, 1, 7, 10]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩]
def t26266 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) .done .done))
def c26292 : Cut := ⟨26292,[(61899580330248853,62489100142917890),(84890853024341283,86659412462348393),(4863538454519552,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-10676079073393257,-9687242798473938),(3399620991714097,3739583090885507),(-2152720621883098,-1614540466412324)]⟩
def f26292 : AnnotatedLeaf := [⟨⟨33975818806978546,[0, 5, 10, 3, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨38081775230949389,[0, 2, 5, 10, 3, 11, 7, 12]⟩,(.cut 3 7 true (.side 3 true) .terminal .terminal)⟩]
def t26292 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done .done) .done)
def c26373 : Cut := ⟨26373,[(0,2358079250676146),(123799160660497704,125567720098504814),(3537118876014220,14148475504056880),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,4305441243766194)]⟩
def f26373 : AnnotatedLeaf := [⟨⟨18573140659699451,[4, 0, 2, 8, 3, 1, 6]⟩,.terminal⟩,⟨⟨53484453378228484,[4, 7, 0, 2, 8, 5, 1, 6]⟩,(.rotate 7 .terminal)⟩]
def t26373 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def c26451 : Cut := ⟨26451,[(9432317002704587,18864634005409174),(145021873916583025,148558992792597245),(14148475504056880,21222713256085320),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,8159090380113834),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f26451 : AnnotatedLeaf := [⟨⟨47693188436510294,[0, 9, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24364405601417641,[0, 9, 8, 3, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t26451 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done .done) .done)
def c26464 : Cut := ⟨26464,[(16506554754733027,18864634005409174),(159170349420639905,162707468296654125),(0,7074237752028440),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f26464 : AnnotatedLeaf := [⟨⟨36899652098128295,[0, 8, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨35157941939799640,[0, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t26464 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def c26516 : Cut := ⟨26516,[(0,1179039625338073),(120262041784483484,127336279536511924),(3537118876014220,7074237752028440),(20397725950284586,21757574346970226),(8610882487532388,11419414404849416),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(8159090380113834,8839014578456653),(2152720621883097,4305441243766194)]⟩
def f26516 : AnnotatedLeaf := [⟨⟨27494929543824128,[0, 2, 1, 3, 11, 4, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨44562664494103807,[0, 8, 10, 11, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t26516 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done .done))
def c26689 : Cut := ⟨26689,[(0,2358079250676146),(311266461089251372,313035020527258482),(0,14148475504056880),(-19037877553598949,-16318180760227671),(8072702332061613,8610882487532388),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,4305441243766194)]⟩
def f26689 : AnnotatedLeaf := [⟨⟨53554500637450348,[5, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18503093400477587,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t26689 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done .done) .done)
def cuts : List Cut := [c26263,c26266,c26292,c26373,c26451,c26464,c26516,c26689]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26263,t26263,c26263.box),(f26266,t26266,c26266.box),(f26292,t26292,c26292.box),(f26373,t26373,c26373.box),(f26451,t26451,c26451.box),(f26464,t26464,c26464.box),(f26516,t26516,c26516.box),(f26689,t26689,c26689.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26263 : FifthStrict.CornerKernel.rawCheck f26263 t26263 c26263.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26263 : StrictCut c26263 := physical c26263 f26263 t26263 check26263
theorem check26266 : FifthStrict.CornerKernel.rawCheck f26266 t26266 c26266.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26266 : StrictCut c26266 := physical c26266 f26266 t26266 check26266
theorem check26292 : FifthStrict.CornerKernel.rawCheck f26292 t26292 c26292.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26292 : StrictCut c26292 := physical c26292 f26292 t26292 check26292
theorem check26373 : FifthStrict.CornerKernel.rawCheck f26373 t26373 c26373.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26373 : StrictCut c26373 := physical c26373 f26373 t26373 check26373
theorem check26451 : FifthStrict.CornerKernel.rawCheck f26451 t26451 c26451.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26451 : StrictCut c26451 := physical c26451 f26451 t26451 check26451
theorem check26464 : FifthStrict.CornerKernel.rawCheck f26464 t26464 c26464.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26464 : StrictCut c26464 := physical c26464 f26464 t26464 check26464
theorem check26516 : FifthStrict.CornerKernel.rawCheck f26516 t26516 c26516.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26516 : StrictCut c26516 := physical c26516 f26516 t26516 check26516
theorem check26689 : FifthStrict.CornerKernel.rawCheck f26689 t26689 c26689.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26689 : StrictCut c26689 := physical c26689 f26689 t26689 check26689
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26263
  · exact area26266
  · exact area26292
  · exact area26373
  · exact area26451
  · exact area26464
  · exact area26516
  · exact area26689
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0245
