import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0154
def c13300 : Cut := ⟨13300,[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(14958332363542030,15638256561884849),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f13300 : AnnotatedLeaf := [⟨⟨51059227750447616,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨2794987801280256,[1, 6, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨18203378486200064,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩]
def t13300 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) .done (.branch (0,1) (.branch (0,0) .done .done) .done)))
def c15308 : Cut := ⟨15308,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f15308 : AnnotatedLeaf := [⟨⟨2391082894728192,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨30181300053870080,[6, 2, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨39485211089329664,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩]
def t15308 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (0,0) (.branch (0,3) .done .done) .done) .done))
def c15968 : Cut := ⟨15968,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(0,3537118876014220),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f15968 : AnnotatedLeaf := [⟨⟨33562037296668160,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨25637081815836672,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨12858474925423104,[0, 2, 7, 10, 1, 5]⟩,.terminal⟩]
def t15968 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (0,1) .done (.branch (0,0) .done .done)) .done))
def c17676 : Cut := ⟨17676,[(70742377520284405,71921417145622478),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]⟩
def f17676 : AnnotatedLeaf := [⟨⟨16530539230737152,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨53780503351911168,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨1746551455279616,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩]
def t17676 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done (.branch (2,1) .done (.branch (1,1) .done .done))))
def c17754 : Cut := ⟨17754,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(1768559438007110,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f17754 : AnnotatedLeaf := [⟨⟨1687707326699776,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨52457159697652736,[9, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩,⟨⟨17912727013575424,[12, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩]
def t17754 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done))
def c17857 : Cut := ⟨17857,[(73100456770960552,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f17857 : AnnotatedLeaf := [⟨⟨14990483536169216,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨24196642455078656,[0, 6, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨32870468046680064,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,.terminal⟩]
def t17857 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (2,0) (.branch (2,1) .done .done) .done) .done))
def c18673 : Cut := ⟨18673,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9643263166528827),(-5439393586742557,-4079545190056918),(-2152720621883098,-1032028317361594)]⟩
def f18673 : AnnotatedLeaf := [⟨⟨29446704681740288,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0, 9]⟩,.terminal⟩,⟨⟨24255356042082048,[6, 2, 7, 10, 1, 11, 3, 5, 4, 0, 9]⟩,.terminal⟩,⟨⟨18355533314105600,[0, 9, 6, 2, 7, 1, 8, 12]⟩,.terminal⟩]
def t18673 : CornerProof.Search := (.branch (0,3) (.branch (2,0) .done (.branch (1,1) (.branch (2,1) .done .done) .done)) .done)
def c19117 : Cut := ⟨19117,[(4716158501352293,7074237752028440),(123799160660497704,125567720098504814),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]⟩
def f19117 : AnnotatedLeaf := [⟨⟨28226757555963648,[0, 8, 5, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨37554009335981056,[0, 2, 5, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨6276827145983232,[4, 7, 0, 9, 2, 5, 10, 1]⟩,.terminal⟩]
def t19117 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (2,1) .done (.branch (0,1) .done .done))) .done)
def cuts : List Cut := [c13300,c15308,c15968,c17676,c17754,c17857,c18673,c19117]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f13300,t13300,c13300.box),(f15308,t15308,c15308.box),(f15968,t15968,c15968.box),(f17676,t17676,c17676.box),(f17754,t17754,c17754.box),(f17857,t17857,c17857.box),(f18673,t18673,c18673.box),(f19117,t19117,c19117.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check13300 : FifthStrict.CornerKernel.rawCheck f13300 t13300 c13300.box = true := check_of_batch batchCheckOK 0 rfl
theorem area13300 : StrictCut c13300 := physical c13300 f13300 t13300 check13300
theorem check15308 : FifthStrict.CornerKernel.rawCheck f15308 t15308 c15308.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15308 : StrictCut c15308 := physical c15308 f15308 t15308 check15308
theorem check15968 : FifthStrict.CornerKernel.rawCheck f15968 t15968 c15968.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15968 : StrictCut c15968 := physical c15968 f15968 t15968 check15968
theorem check17676 : FifthStrict.CornerKernel.rawCheck f17676 t17676 c17676.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17676 : StrictCut c17676 := physical c17676 f17676 t17676 check17676
theorem check17754 : FifthStrict.CornerKernel.rawCheck f17754 t17754 c17754.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17754 : StrictCut c17754 := physical c17754 f17754 t17754 check17754
theorem check17857 : FifthStrict.CornerKernel.rawCheck f17857 t17857 c17857.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17857 : StrictCut c17857 := physical c17857 f17857 t17857 check17857
theorem check18673 : FifthStrict.CornerKernel.rawCheck f18673 t18673 c18673.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18673 : StrictCut c18673 := physical c18673 f18673 t18673 check18673
theorem check19117 : FifthStrict.CornerKernel.rawCheck f19117 t19117 c19117.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19117 : StrictCut c19117 := physical c19117 f19117 t19117 check19117
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area13300
  · exact area15308
  · exact area15968
  · exact area17676
  · exact area17754
  · exact area17857
  · exact area18673
  · exact area19117
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0154
