import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0188
def c5304 : Cut := ⟨5304,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f5304 : AnnotatedLeaf := [⟨⟨246600189010944,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨51926742192566272,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨18612297663854080,[6, 2, 7, 1, 11, 12, 0]⟩,.terminal⟩,⟨⟨1271953992496640,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩]
def t5304 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (0,3) .done (.branch (2,0) (.branch (0,0) .done .done) .done))) .done)
def c5532 : Cut := ⟨5532,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(0,3537118876014220),(-11558711371827934,-10878787173485114),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f5532 : AnnotatedLeaf := [⟨⟨45783548077590784,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨10694222941311232,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨9854096729929984,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨5725726289095936,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩]
def t5532 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (2,1) (.branch (0,1) .done (.branch (0,0) .done .done)) .done) .done))
def c5764 : Cut := ⟨5764,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-8148231660980290,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,-231837382481688)]⟩
def f5764 : AnnotatedLeaf := [⟨⟨19587935827341568,[2, 1, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨12666840577797632,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨16867621819893504,[6, 2, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨22935195812895232,[2, 1, 11, 12, 0, 9, 6]⟩,.terminal⟩]
def t5764 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done (.branch (0,0) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)) .done)
def c5888 : Cut := ⟨5888,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-7534522176590841),(-10198862975142295,-9518938776799475),(-8610882487532389,-7534522176590841),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f5888 : AnnotatedLeaf := [⟨⟨670316054408192,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨7104897832076288,[6, 2, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨47974146926362624,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨16308233225080832,[5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩]
def t5888 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (0,1) .done (.branch (2,3) .done (.branch (1,0) .done .done)))) .done)
def c5930 : Cut := ⟨5930,[(0,2358079250676146),(123799160660497704,125567720098504814),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f5930 : AnnotatedLeaf := [⟨⟨27595031951973632,[7, 0, 2, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨18506536087788544,[7, 0, 2, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨19820865110426112,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨6135160887739648,[4, 7, 0, 2, 8, 3, 1, 11]⟩,.terminal⟩]
def t5930 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (2,0) (.branch (2,3) (.branch (0,3) .done .done) .done) .done)) .done)
def c6123 : Cut := ⟨6123,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f6123 : AnnotatedLeaf := [⟨⟨30945442747711744,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨23961909729912832,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨10379777689266176,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨6770463871037184,[0, 6, 2, 10, 1, 3, 12]⟩,.terminal⟩]
def t6123 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) (.branch (0,1) (.branch (2,0) (.branch (0,0) .done .done) .done) .done) .done))
def c6785 : Cut := ⟨6785,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f6785 : AnnotatedLeaf := [⟨⟨17169245708071936,[6, 2, 7, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨5975808181307392,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨38891091196361216,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨10021448952187392,[6, 2, 1, 11, 4, 12, 0]⟩,.terminal⟩]
def t6785 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (0,3) .done (.branch (1,1) .done (.branch (1,3) .done .done))) .done) .done)
def c7173 : Cut := ⟨7173,[(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f7173 : AnnotatedLeaf := [⟨⟨19201250014448128,[7, 0, 2, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨10393705910654720,[7, 0, 2, 8, 5, 1, 4]⟩,.terminal⟩,⟨⟨34398776514358528,[7, 0, 2, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨8063861598466560,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩]
def t7173 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (0,1) .done .done)) .done)))
def cuts : List Cut := [c5304,c5532,c5764,c5888,c5930,c6123,c6785,c7173]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5304,t5304,c5304.box),(f5532,t5532,c5532.box),(f5764,t5764,c5764.box),(f5888,t5888,c5888.box),(f5930,t5930,c5930.box),(f6123,t6123,c6123.box),(f6785,t6785,c6785.box),(f7173,t7173,c7173.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5304 : FifthStrict.CornerKernel.rawCheck f5304 t5304 c5304.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5304 : StrictCut c5304 := physical c5304 f5304 t5304 check5304
theorem check5532 : FifthStrict.CornerKernel.rawCheck f5532 t5532 c5532.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5532 : StrictCut c5532 := physical c5532 f5532 t5532 check5532
theorem check5764 : FifthStrict.CornerKernel.rawCheck f5764 t5764 c5764.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5764 : StrictCut c5764 := physical c5764 f5764 t5764 check5764
theorem check5888 : FifthStrict.CornerKernel.rawCheck f5888 t5888 c5888.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5888 : StrictCut c5888 := physical c5888 f5888 t5888 check5888
theorem check5930 : FifthStrict.CornerKernel.rawCheck f5930 t5930 c5930.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5930 : StrictCut c5930 := physical c5930 f5930 t5930 check5930
theorem check6123 : FifthStrict.CornerKernel.rawCheck f6123 t6123 c6123.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6123 : StrictCut c6123 := physical c6123 f6123 t6123 check6123
theorem check6785 : FifthStrict.CornerKernel.rawCheck f6785 t6785 c6785.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6785 : StrictCut c6785 := physical c6785 f6785 t6785 check6785
theorem check7173 : FifthStrict.CornerKernel.rawCheck f7173 t7173 c7173.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7173 : StrictCut c7173 := physical c7173 f7173 t7173 check7173
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5304
  · exact area5532
  · exact area5764
  · exact area5888
  · exact area5930
  · exact area6123
  · exact area6785
  · exact area7173
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0188
