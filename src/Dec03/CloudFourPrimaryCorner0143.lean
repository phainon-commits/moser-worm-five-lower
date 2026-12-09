import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0143
def c4057 : Cut := ⟨4057,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8072702332061615,-7534522176590841),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f4057 : AnnotatedLeaf := [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩]
def t4057 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (0,1) (.branch (0,0) .done .done) .done) .done))
def c4058 : Cut := ⟨4058,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8072702332061615,-7534522176590841),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f4058 : AnnotatedLeaf := [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩]
def t4058 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (0,1) (.branch (0,0) .done .done) .done) .done))
def c4065 : Cut := ⟨4065,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8072702332061615,-7534522176590841),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f4065 : AnnotatedLeaf := [⟨⟨72057594037927936,[5, 0, 6, 2, 7, 1, 3]⟩,.terminal⟩]
def t4065 : CornerProof.Search := (.branch (1,3) .done (.branch (0,3) (.branch (0,1) (.branch (0,0) .done .done) .done) .done))
def c13321 : Cut := ⟨13321,[(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-5381801554707744,-4599348317176213),(5779355685913965,6119317785085375),(-8610882487532389,-7534522176590841),(1699810495857048,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f13321 : AnnotatedLeaf := [⟨⟨72057594037927936,[3, 4, 12, 0, 2, 10, 1]⟩,.terminal⟩]
def t13321 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) (.branch (2,1) (.branch (0,3) .done .done) .done) .done))
def c16320 : Cut := ⟨16320,[(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8522777667302214,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-4305441243766195,0)]⟩
def f16320 : AnnotatedLeaf := [⟨⟨72057594037927936,[11, 4, 0, 2, 10, 1]⟩,.terminal⟩]
def t16320 : CornerProof.Search := (.branch (0,3) .done (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done))
def c16321 : Cut := ⟨16321,[(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(14148475504056880,17685594380071100),(-21757574346970227,-19037877553598949),(-8518209215840210,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-4305441243766195,0)]⟩
def f16321 : AnnotatedLeaf := [⟨⟨72057594037927936,[11, 4, 0, 2, 10, 1]⟩,.terminal⟩]
def t16321 : CornerProof.Search := (.branch (0,3) .done (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done))
def c16645 : Cut := ⟨16645,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-12691184822758660,-11839963420357035),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f16645 : AnnotatedLeaf := [⟨⟨72057594037927936,[3, 5, 12, 0, 9, 6, 7]⟩,.terminal⟩]
def t16645 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) (.branch (1,1) .done (.branch (0,1) .done .done)) .done))
def c25952 : Cut := ⟨25952,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-115212887107242),(-2719696793371279,-1359848396685640),(0,2152720621883097)]⟩
def f25952 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t25952 : CornerProof.Search := (.branch (2,1) (.branch (1,3) .done (.branch (1,1) (.branch (1,0) .done .done) .done)) .done)
def cuts : List Cut := [c4057,c4058,c4065,c13321,c16320,c16321,c16645,c25952]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4057,t4057,c4057.box),(f4058,t4058,c4058.box),(f4065,t4065,c4065.box),(f13321,t13321,c13321.box),(f16320,t16320,c16320.box),(f16321,t16321,c16321.box),(f16645,t16645,c16645.box),(f25952,t25952,c25952.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4057 : FifthStrict.CornerKernel.rawCheck f4057 t4057 c4057.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4057 : StrictCut c4057 := physical c4057 f4057 t4057 check4057
theorem check4058 : FifthStrict.CornerKernel.rawCheck f4058 t4058 c4058.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4058 : StrictCut c4058 := physical c4058 f4058 t4058 check4058
theorem check4065 : FifthStrict.CornerKernel.rawCheck f4065 t4065 c4065.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4065 : StrictCut c4065 := physical c4065 f4065 t4065 check4065
theorem check13321 : FifthStrict.CornerKernel.rawCheck f13321 t13321 c13321.box = true := check_of_batch batchCheckOK 3 rfl
theorem area13321 : StrictCut c13321 := physical c13321 f13321 t13321 check13321
theorem check16320 : FifthStrict.CornerKernel.rawCheck f16320 t16320 c16320.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16320 : StrictCut c16320 := physical c16320 f16320 t16320 check16320
theorem check16321 : FifthStrict.CornerKernel.rawCheck f16321 t16321 c16321.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16321 : StrictCut c16321 := physical c16321 f16321 t16321 check16321
theorem check16645 : FifthStrict.CornerKernel.rawCheck f16645 t16645 c16645.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16645 : StrictCut c16645 := physical c16645 f16645 t16645 check16645
theorem check25952 : FifthStrict.CornerKernel.rawCheck f25952 t25952 c25952.box = true := check_of_batch batchCheckOK 7 rfl
theorem area25952 : StrictCut c25952 := physical c25952 f25952 t25952 check25952
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4057
  · exact area4058
  · exact area4065
  · exact area13321
  · exact area16320
  · exact area16321
  · exact area16645
  · exact area25952
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0143
