import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0125
def c28712 : Cut := ⟨28712,[(70742377520284405,75458536021636699),(339563412097365133,360786125353450453),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-4305441243766195),(5439393586742556,6799241983428195),(-4305441243766195,0)]⟩
def f28712 : AnnotatedLeaf := [⟨⟨24052201159326352,[0, 6, 2, 7, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11925826312663906,[0, 6, 2, 7, 10, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5705794547126042,[0, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30373772018811634,[0, 2, 7, 10, 11, 8, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t28712 : CornerProof.Search := (.branch (1,0) .done .done)
def c28779 : Cut := ⟨28779,[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f28779 : AnnotatedLeaf := [⟨⟨8519659879323380,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11538058098123992,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4106797264035670,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨47893078796444892,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t28779 : CornerProof.Search := (.branch (1,3) .done .done)
def c28853 : Cut := ⟨28853,[(68384298269608258,69563337894946331),(343984810692382908,344869090411386463),(0,7074237752028440),(16318180760227669,19037877553598947),(-9149062643003164,-8610882487532389),(13598483966856391,14278408165199210),(-10225422953944712,-9687242798473938),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f28853 : AnnotatedLeaf := [⟨⟨24981134010766903,[0, 6, 2, 7, 3, 8, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨16954313919363376,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15808826092330264,[0, 9, 2, 7, 10, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14313320015467391,[0, 2, 7, 10, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t28853 : CornerProof.Search := (.branch (0,3) .done .done)
def c28894 : Cut := ⟨28894,[(66026219018932111,70742377520284405),(339563412097365133,367860363105478894),(10611356628042660,14148475504056880),(10878787173485113,12238635570170752),(-11675879631821388,-8610882487532389),(0,10878787173485113),(-12916323731298583,-6438566523526617),(5439393586742556,6799241983428195),(-1076360310941549,0)]⟩
def f28894 : AnnotatedLeaf := [⟨⟨441180834062934,[0, 2, 7, 1, 11, 8]⟩,(.cut 0 2 true (.side 2 true) .terminal .terminal)⟩,⟨⟨41236765464720326,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4809607620777681,[2, 7, 1, 11, 5, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25570040118366994,[0, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t28894 : CornerProof.Search := (.branch (1,3) .done .done)
def c28895 : Cut := ⟨28895,[(66026219018932111,70742377520284405),(339563412097365133,367860363105478894),(10611356628042660,14148475504056880),(12238635570170752,13598483966856391),(-11610676156128348,-8610882487532389),(366615347522110,10878787173485113),(-12916323731298583,-6438566523526617),(5439393586742556,6799241983428195),(-1076360310941549,0)]⟩
def f28895 : AnnotatedLeaf := [⟨⟨1077052352074688,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨35898552269222066,[0, 2, 7, 1, 11, 4]⟩,(.cut 0 2 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24690875645688588,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10391113770942591,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t28895 : CornerProof.Search := (.branch (1,0) .done .done)
def c28897 : Cut := ⟨28897,[(68384298269608258,70742377520284405),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,6799241983428195),(-1076360310941549,0)]⟩
def f28897 : AnnotatedLeaf := [⟨⟨1077052352074688,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨35898552269222066,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨24690875645688588,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨10391113770942591,[0, 6, 2, 10, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩]
def t28897 : CornerProof.Search := (.branch (1,3) .done .done)
def c28933 : Cut := ⟨28933,[(58951981266903670,61310060517579817),(84890853024341283,88427971900355503),(0,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-8610882487532389,-4408593130783368),(0,2719696793371278),(-2152720621883098,0)]⟩
def f28933 : AnnotatedLeaf := [⟨⟨6298870843865889,[0, 8, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9520916145266265,[0, 8, 2, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨32676408753321016,[0, 9, 2, 1, 3, 4, 7, 12]⟩,(.cut 2 7 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨23561398295474763,[0, 9, 8, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 4 9 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩]
def t28933 : CornerProof.Search := (.branch (1,1) .done .done)
def c28934 : Cut := ⟨28934,[(61310060517579817,63668139768255964),(83122293586334172,84890853024341283),(3537118876014220,10611356628042660),(5439393586742556,10878787173485113),(-6458161865649292,-2793806227399436),(-2719696793371279,-1359848396685640),(-7534522176590841,-6996342021120067),(0,2719696793371278),(-2152720621883098,0)]⟩
def f28934 : AnnotatedLeaf := [⟨⟨1313806944773525,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37422571608103341,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13166794198792163,[0, 9, 8, 5, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20154421286258905,[0, 8, 5, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t28934 : CornerProof.Search := (.branch (2,3) .done .done)
def cuts : List Cut := [c28712,c28779,c28853,c28894,c28895,c28897,c28933,c28934]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28712,t28712,c28712.box),(f28779,t28779,c28779.box),(f28853,t28853,c28853.box),(f28894,t28894,c28894.box),(f28895,t28895,c28895.box),(f28897,t28897,c28897.box),(f28933,t28933,c28933.box),(f28934,t28934,c28934.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28712 : FifthStrict.CornerKernel.rawCheck f28712 t28712 c28712.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28712 : StrictCut c28712 := physical c28712 f28712 t28712 check28712
theorem check28779 : FifthStrict.CornerKernel.rawCheck f28779 t28779 c28779.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28779 : StrictCut c28779 := physical c28779 f28779 t28779 check28779
theorem check28853 : FifthStrict.CornerKernel.rawCheck f28853 t28853 c28853.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28853 : StrictCut c28853 := physical c28853 f28853 t28853 check28853
theorem check28894 : FifthStrict.CornerKernel.rawCheck f28894 t28894 c28894.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28894 : StrictCut c28894 := physical c28894 f28894 t28894 check28894
theorem check28895 : FifthStrict.CornerKernel.rawCheck f28895 t28895 c28895.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28895 : StrictCut c28895 := physical c28895 f28895 t28895 check28895
theorem check28897 : FifthStrict.CornerKernel.rawCheck f28897 t28897 c28897.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28897 : StrictCut c28897 := physical c28897 f28897 t28897 check28897
theorem check28933 : FifthStrict.CornerKernel.rawCheck f28933 t28933 c28933.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28933 : StrictCut c28933 := physical c28933 f28933 t28933 check28933
theorem check28934 : FifthStrict.CornerKernel.rawCheck f28934 t28934 c28934.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28934 : StrictCut c28934 := physical c28934 f28934 t28934 check28934
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28712
  · exact area28779
  · exact area28853
  · exact area28894
  · exact area28895
  · exact area28897
  · exact area28933
  · exact area28934
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0125
