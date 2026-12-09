import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0115
def c5012 : Cut := ⟨5012,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f5012 : AnnotatedLeaf := [⟨⟨32518652669394688,[9, 6, 2, 1, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨20863608819281152,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨10481393926978560,[6, 2, 1, 11, 4, 12, 0, 9]⟩,.terminal⟩,⟨⟨8193938622273536,[6, 2, 7, 1, 8, 12, 0]⟩,.terminal⟩]
def t5012 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (2,0) .done .done)) .done)
def c5399 : Cut := ⟨5399,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-7534522176590841,-6458161865649292),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f5399 : AnnotatedLeaf := [⟨⟨14256912676819968,[5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨11709909188257280,[0, 6, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨17171020033035264,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨28919752139815424,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩]
def t5399 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) .done (.branch (0,3) .done .done)))
def c5593 : Cut := ⟨5593,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-10763603109415486,-9452021591376226),(-5439393586742557,-2719696793371279),(-2152720621883098,-840780977601469)]⟩
def f5593 : AnnotatedLeaf := [⟨⟨5298389074983424,[2, 1, 5, 4, 0, 6]⟩,.terminal⟩,⟨⟨59976851306967808,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨5652681693252864,[6, 2, 1, 11, 12, 0]⟩,.terminal⟩,⟨⟨1129671962723840,[1, 12, 0, 9, 6, 2]⟩,.terminal⟩]
def t5593 : CornerProof.Search := (.branch (1,3) .done (.branch (2,1) (.branch (0,1) .done .done) .done))
def c5807 : Cut := ⟨5807,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f5807 : AnnotatedLeaf := [⟨⟨14792272621138176,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,.terminal⟩,⟨⟨16227024652903168,[6, 2, 7, 1, 11, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨28564923062489856,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨12473373701396736,[2, 1, 8, 5, 12, 0, 9, 6]⟩,.terminal⟩]
def t5807 : CornerProof.Search := (.branch (0,3) (.branch (1,1) (.branch (1,3) .done .done) .done) .done)
def c5826 : Cut := ⟨5826,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f5826 : AnnotatedLeaf := [⟨⟨24570065092349696,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨13083616624115968,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨14003905504976640,[8, 4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨20400006816485632,[8, 5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩]
def t5826 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (1,1) .done .done)))
def c7175 : Cut := ⟨7175,[(0,4716158501352293),(123799160660497704,127336279536511924),(0,3537118876014220),(-13598483966856393,-12238635570170754),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f7175 : AnnotatedLeaf := [⟨⟨18708145158557952,[7, 0, 2, 8, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨35661230102486272,[7, 0, 2, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨7183463220295680,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨10504755556588032,[7, 0, 2, 8, 5, 1, 11, 4]⟩,.terminal⟩]
def t7175 : CornerProof.Search := (.branch (2,1) (.branch (0,3) .done (.branch (2,3) .done .done)) .done)
def c7645 : Cut := ⟨7645,[(66026219018932111,70742377520284405),(341331971535372243,343100530973379353),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f7645 : AnnotatedLeaf := [⟨⟨31876042337924864,[6, 2, 7, 1, 8, 5, 4, 12, 0]⟩,.terminal⟩,⟨⟨15333875373079808,[6, 2, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨14091658763740672,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨10756017563182592,[6, 2, 7, 10, 1, 8, 5, 4, 12, 0]⟩,.terminal⟩]
def t7645 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (0,3) .done .done) .done))
def c8015 : Cut := ⟨8015,[(66026219018932111,70742377520284405),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f8015 : AnnotatedLeaf := [⟨⟨9422353379851520,[6, 2, 7, 10, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨43377577332318720,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨8804086555002368,[6, 2, 10, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨10453576770755328,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩]
def t8015 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (2,0) .done .done)))
def cuts : List Cut := [c5012,c5399,c5593,c5807,c5826,c7175,c7645,c8015]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5012,t5012,c5012.box),(f5399,t5399,c5399.box),(f5593,t5593,c5593.box),(f5807,t5807,c5807.box),(f5826,t5826,c5826.box),(f7175,t7175,c7175.box),(f7645,t7645,c7645.box),(f8015,t8015,c8015.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5012 : FifthStrict.CornerKernel.rawCheck f5012 t5012 c5012.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5012 : StrictCut c5012 := physical c5012 f5012 t5012 check5012
theorem check5399 : FifthStrict.CornerKernel.rawCheck f5399 t5399 c5399.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5399 : StrictCut c5399 := physical c5399 f5399 t5399 check5399
theorem check5593 : FifthStrict.CornerKernel.rawCheck f5593 t5593 c5593.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5593 : StrictCut c5593 := physical c5593 f5593 t5593 check5593
theorem check5807 : FifthStrict.CornerKernel.rawCheck f5807 t5807 c5807.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5807 : StrictCut c5807 := physical c5807 f5807 t5807 check5807
theorem check5826 : FifthStrict.CornerKernel.rawCheck f5826 t5826 c5826.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5826 : StrictCut c5826 := physical c5826 f5826 t5826 check5826
theorem check7175 : FifthStrict.CornerKernel.rawCheck f7175 t7175 c7175.box = true := check_of_batch batchCheckOK 5 rfl
theorem area7175 : StrictCut c7175 := physical c7175 f7175 t7175 check7175
theorem check7645 : FifthStrict.CornerKernel.rawCheck f7645 t7645 c7645.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7645 : StrictCut c7645 := physical c7645 f7645 t7645 check7645
theorem check8015 : FifthStrict.CornerKernel.rawCheck f8015 t8015 c8015.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8015 : StrictCut c8015 := physical c8015 f8015 t8015 check8015
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5012
  · exact area5399
  · exact area5593
  · exact area5807
  · exact area5826
  · exact area7175
  · exact area7645
  · exact area8015
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0115
