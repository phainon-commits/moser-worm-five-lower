import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0238
def c16676 : Cut := ⟨16676,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(0,3537118876014220),(10878787173485113,12238635570170752),(-7363824221498452,-6458161865649292),(5439393586742556,6799241983428195),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f16676 : AnnotatedLeaf := [⟨⟨27576736602392982,[0, 9, 2, 10, 1, 3, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨44480857435534953,[0, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t16676 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) .done .done))
def c16709 : Cut := ⟨16709,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f16709 : AnnotatedLeaf := [⟨⟨26884427342945307,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨45173166694982628,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t16709 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done .done) .done)
def c16904 : Cut := ⟨16904,[(70742377520284405,75458536021636699),(339563412097365133,343100530973379353),(0,14148475504056880),(-8159090380113836,-5439393586742557),(-7534522176590841,-6458161865649292),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f16904 : AnnotatedLeaf := [⟨⟨29891649356853042,[0, 6, 2, 7, 1, 3, 5]⟩,.terminal⟩,⟨⟨42165944681074893,[0, 6, 2, 7, 1, 5]⟩,.terminal⟩]
def t16904 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) .done .done))
def c17026 : Cut := ⟨17026,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-8610882487532389,-7534522176590841),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f17026 : AnnotatedLeaf := [⟨⟨48617174750292924,[2, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨23440419287635011,[0, 9, 2, 10, 3, 4]⟩,(.rotate 5 .terminal)⟩]
def t17026 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done .done) .done)
def c17073 : Cut := ⟨17073,[(63668139768255964,66026219018932111),(84890853024341283,86659412462348393),(7074237752028440,10611356628042660),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,9518938776799473),(-10320677328655329,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f17073 : AnnotatedLeaf := [⟨⟨4856470205002653,[0, 2, 5, 1, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨67201123832925282,[0, 9, 5, 1, 3, 11, 7, 4, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t17073 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done .done) .done)
def c17076 : Cut := ⟨17076,[(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f17076 : AnnotatedLeaf := [⟨⟨46046922956998111,[0, 9, 2, 10, 3, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨26010671080929824,[0, 8, 5, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def t17076 : CornerProof.Search := (.branch (2,1) .done (.branch (0,0) .done .done))
def c17080 : Cut := ⟨17080,[(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f17080 : AnnotatedLeaf := [⟨⟨42887509467817155,[0, 9, 2, 5, 10, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29170084570110780,[0, 5, 3, 7, 12]⟩,.terminal⟩]
def t17080 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done .done) .done)
def c17130 : Cut := ⟨17130,[(0,4716158501352293),(125567720098504814,127336279536511924),(0,3537118876014220),(-14958332363542032,-13598483966856393),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f17130 : AnnotatedLeaf := [⟨⟨27346999050259152,[4, 7, 9, 0, 2, 8, 10, 1, 11]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨44710594987668783,[4, 7, 0, 2, 8, 10, 1, 11]⟩,(.rotate 1 .terminal)⟩]
def t17130 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done .done))
def cuts : List Cut := [c16676,c16709,c16904,c17026,c17073,c17076,c17080,c17130]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16676,t16676,c16676.box),(f16709,t16709,c16709.box),(f16904,t16904,c16904.box),(f17026,t17026,c17026.box),(f17073,t17073,c17073.box),(f17076,t17076,c17076.box),(f17080,t17080,c17080.box),(f17130,t17130,c17130.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16676 : FifthStrict.CornerKernel.rawCheck f16676 t16676 c16676.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16676 : StrictCut c16676 := physical c16676 f16676 t16676 check16676
theorem check16709 : FifthStrict.CornerKernel.rawCheck f16709 t16709 c16709.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16709 : StrictCut c16709 := physical c16709 f16709 t16709 check16709
theorem check16904 : FifthStrict.CornerKernel.rawCheck f16904 t16904 c16904.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16904 : StrictCut c16904 := physical c16904 f16904 t16904 check16904
theorem check17026 : FifthStrict.CornerKernel.rawCheck f17026 t17026 c17026.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17026 : StrictCut c17026 := physical c17026 f17026 t17026 check17026
theorem check17073 : FifthStrict.CornerKernel.rawCheck f17073 t17073 c17073.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17073 : StrictCut c17073 := physical c17073 f17073 t17073 check17073
theorem check17076 : FifthStrict.CornerKernel.rawCheck f17076 t17076 c17076.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17076 : StrictCut c17076 := physical c17076 f17076 t17076 check17076
theorem check17080 : FifthStrict.CornerKernel.rawCheck f17080 t17080 c17080.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17080 : StrictCut c17080 := physical c17080 f17080 t17080 check17080
theorem check17130 : FifthStrict.CornerKernel.rawCheck f17130 t17130 c17130.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17130 : StrictCut c17130 := physical c17130 f17130 t17130 check17130
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16676
  · exact area16709
  · exact area16904
  · exact area17026
  · exact area17073
  · exact area17076
  · exact area17080
  · exact area17130
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0238
