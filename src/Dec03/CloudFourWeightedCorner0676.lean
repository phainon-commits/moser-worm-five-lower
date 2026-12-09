import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0676
def c16950 : Cut := ⟨16950,[(16506554754733027,18864634005409174),(106113566280426603,113187804032455044),(10611356628042660,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,11565838318238247),(-10878787173485114,-5439393586742557),(-2152720621883098,0)]⟩
def f16950 : AnnotatedLeaf := [⟨⟨48504602197546419,[7, 0, 2, 5, 1, 6]⟩,.terminal⟩,⟨⟨20631957914702547,[4, 8, 2, 5, 1]⟩,.terminal⟩,⟨⟨2921033925678969,[2, 5, 1, 4, 0]⟩,.terminal⟩]
def t16950 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (0,0) .done (.branch (0,3) .done .done))))
def c17069 : Cut := ⟨17069,[(62489100142917890,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2421810699618486,-2152720621883098)]⟩
def f17069 : AnnotatedLeaf := [⟨⟨3093449733813221,[0, 9, 5, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4117669746169677,[0, 9, 8, 5, 1, 7, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨64846474557945037,[0, 9, 5, 10, 1, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t17069 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done (.branch (2,0) .done (.branch (1,0) .done .done))))
def c17154 : Cut := ⟨17154,[(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-10878787173485114,-10198862975142295),(6458161865649291,8610882487532388),(-11558711371827934,-11218749272656524),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f17154 : AnnotatedLeaf := [⟨⟨3221557183258363,[0, 2, 8, 5, 10, 1, 4, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨35312144398407271,[4, 7, 0, 2, 5, 10, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨33523892456262300,[0, 2, 8, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t17154 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (1,1) .done (.branch (0,3) .done .done))) .done)
def c17184 : Cut := ⟨17184,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f17184 : AnnotatedLeaf := [⟨⟨48434387692648793,[0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3042705839342990,[4, 0, 8, 5, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨20580500505936152,[4, 7, 8, 5, 10, 1, 11]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t17184 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (2,3) (.branch (0,0) .done .done) .done) .done) .done)
def c17193 : Cut := ⟨17193,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f17193 : AnnotatedLeaf := [⟨⟨29451258418135952,[9, 8, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨36142068025969482,[4, 0, 8, 1, 11, 6]⟩,(.rotate 2 .terminal)⟩,⟨⟨6464267593822501,[4, 9, 2, 1, 11, 6]⟩,(.rotate 2 .terminal)⟩]
def t17193 : CornerProof.Search := (.branch (1,3) (.branch (0,1) (.branch (2,3) (.branch (1,0) .done .done) .done) .done) .done)
def c17296 : Cut := ⟨17296,[(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,14148475504056880),(16318180760227669,19037877553598947),(6458161865649291,8610882487532388),(5439393586742556,16318180760227669),(10763603109415485,12916323731298582),(0,5439393586742556),(0,4305441243766194)]⟩
def f17296 : AnnotatedLeaf := [⟨⟨21472007457138946,[2, 3, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨430841866786026,[0, 8, 1, 4, 7]⟩,.terminal⟩,⟨⟨50154744714002963,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t17296 : CornerProof.Search := (.branch (1,1) (.branch (0,3) (.branch (0,0) (.branch (0,1) .done .done) .done) .done) .done)
def c17311 : Cut := ⟨17311,[(16506554754733027,18864634005409174),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(5439393586742556,10878787173485113),(12916323731298582,15069044353181679),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f17311 : AnnotatedLeaf := [⟨⟨22240297298504451,[0, 5, 1, 6, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29081096150581416,[9, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨20736200588842067,[0, 8, 5, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t17311 : CornerProof.Search := (.branch (0,1) (.branch (2,0) .done (.branch (1,3) .done (.branch (2,1) .done .done))) .done)
def c17361 : Cut := ⟨17361,[(9432317002704587,10611356628042660),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(8159090380113834,9518938776799473),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(1359848396685639,2039772595028458),(0,2152720621883097)]⟩
def f17361 : AnnotatedLeaf := [⟨⟨3226762047390911,[0, 9, 8, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨36516523527953295,[0, 8, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32314308462583729,[2, 1, 11, 6, 4, 7, 0]⟩,.terminal⟩]
def t17361 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,0) (.branch (1,3) .done .done) .done)) .done)
def cuts : List Cut := [c16950,c17069,c17154,c17184,c17193,c17296,c17311,c17361]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16950,t16950,c16950.box),(f17069,t17069,c17069.box),(f17154,t17154,c17154.box),(f17184,t17184,c17184.box),(f17193,t17193,c17193.box),(f17296,t17296,c17296.box),(f17311,t17311,c17311.box),(f17361,t17361,c17361.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16950 : FifthStrict.CornerKernel.rawCheck f16950 t16950 c16950.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16950 : StrictCut c16950 := physical c16950 f16950 t16950 check16950
theorem check17069 : FifthStrict.CornerKernel.rawCheck f17069 t17069 c17069.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17069 : StrictCut c17069 := physical c17069 f17069 t17069 check17069
theorem check17154 : FifthStrict.CornerKernel.rawCheck f17154 t17154 c17154.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17154 : StrictCut c17154 := physical c17154 f17154 t17154 check17154
theorem check17184 : FifthStrict.CornerKernel.rawCheck f17184 t17184 c17184.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17184 : StrictCut c17184 := physical c17184 f17184 t17184 check17184
theorem check17193 : FifthStrict.CornerKernel.rawCheck f17193 t17193 c17193.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17193 : StrictCut c17193 := physical c17193 f17193 t17193 check17193
theorem check17296 : FifthStrict.CornerKernel.rawCheck f17296 t17296 c17296.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17296 : StrictCut c17296 := physical c17296 f17296 t17296 check17296
theorem check17311 : FifthStrict.CornerKernel.rawCheck f17311 t17311 c17311.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17311 : StrictCut c17311 := physical c17311 f17311 t17311 check17311
theorem check17361 : FifthStrict.CornerKernel.rawCheck f17361 t17361 c17361.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17361 : StrictCut c17361 := physical c17361 f17361 t17361 check17361
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16950
  · exact area17069
  · exact area17154
  · exact area17184
  · exact area17193
  · exact area17296
  · exact area17311
  · exact area17361
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0676
