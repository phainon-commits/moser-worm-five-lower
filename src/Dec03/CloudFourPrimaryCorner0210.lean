import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0210
def c4638 : Cut := ⟨4638,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f4638 : AnnotatedLeaf := [⟨⟨10837593183131904,[6, 2, 1, 11, 12, 0, 9]⟩,.terminal⟩,⟨⟨57312438382491904,[6, 2, 7, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨3907562472304128,[6, 2, 1, 12, 0, 9]⟩,.terminal⟩]
def t4638 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) (.branch (1,3) .done (.branch (1,1) .done (.branch (2,0) .done (.branch (1,0) .done .done)))) .done))
def c5087 : Cut := ⟨5087,[(0,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-13598483966856393,-10878787173485114),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f5087 : AnnotatedLeaf := [⟨⟨62020812337265920,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨3830250124419328,[0, 2, 5, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨6206531576242688,[4, 7, 0, 2, 5, 10, 1]⟩,.terminal⟩]
def t5087 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (0,1) .done (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done .done) .done)))) .done)
def c5427 : Cut := ⟨5427,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f5427 : AnnotatedLeaf := [⟨⟨47840677930265088,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨12279512895451136,[0, 6, 2, 7, 10, 11, 4]⟩,.terminal⟩,⟨⟨11937403212211712,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩]
def t5427 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done (.branch (2,0) (.branch (1,3) .done (.branch (1,0) .done (.branch (2,3) .done .done))) .done)))
def c5565 : Cut := ⟨5565,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f5565 : AnnotatedLeaf := [⟨⟨51324904727404800,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨13996632439750400,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨6736056870772736,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩]
def t5565 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (0,0) .done (.branch (2,0) (.branch (0,1) .done (.branch (1,0) .done .done)) .done)) .done))
def c8201 : Cut := ⟨8201,[(0,1179039625338073),(122030601222490594,122914880941494149),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(8072702332061613,8610882487532388),(5439393586742556,6799241983428195),(9687242798473936,10225422953944710),(0,2719696793371278),(2152720621883097,4305441243766194)]⟩
def f8201 : AnnotatedLeaf := [⟨⟨51363640431448064,[7, 0, 8, 5, 3, 1, 6, 4]⟩,.terminal⟩,⟨⟨20647506590788608,[2, 3, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨46447015691264,[7, 0, 2, 5, 3, 1, 11, 6, 4]⟩,.terminal⟩]
def t8201 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (2,3) .done (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done))) .done)
def c9225 : Cut := ⟨9225,[(66026219018932111,70742377520284405),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4388537340634792),(5439393586742556,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f9225 : AnnotatedLeaf := [⟨⟨18355626350051584,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨25878070722977536,[1, 3, 4, 12, 0, 7, 8]⟩,.terminal⟩,⟨⟨27823896964898816,[4, 0, 7, 8, 10, 1, 3]⟩,.terminal⟩]
def t9225 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done (.branch (0,3) .done (.branch (2,3) .done (.branch (0,0) .done .done))))) .done)
def c9996 : Cut := ⟨9996,[(0,2358079250676146),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(9687242798473936,10225422953944710),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f9996 : AnnotatedLeaf := [⟨⟨3020243886424832,[0, 2, 5, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨33620846116235264,[7, 0, 2, 8, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨35416504035267840,[7, 0, 2, 5, 1, 6, 4]⟩,.terminal⟩]
def t9996 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (1,1) .done (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done))) .done)
def c11650 : Cut := ⟨11650,[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,-205750371712137)]⟩
def f11650 : AnnotatedLeaf := [⟨⟨2569434861381376,[1, 11, 4, 0, 9, 6, 2]⟩,.terminal⟩,⟨⟨60327011589902848,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨9161147586643712,[0, 6, 2, 1, 11, 4]⟩,.terminal⟩]
def t11650 : CornerProof.Search := (.branch (2,1) (.branch (1,3) (.branch (2,3) (.branch (0,3) .done (.branch (0,1) (.branch (1,1) .done .done) .done)) .done) .done) .done)
def cuts : List Cut := [c4638,c5087,c5427,c5565,c8201,c9225,c9996,c11650]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4638,t4638,c4638.box),(f5087,t5087,c5087.box),(f5427,t5427,c5427.box),(f5565,t5565,c5565.box),(f8201,t8201,c8201.box),(f9225,t9225,c9225.box),(f9996,t9996,c9996.box),(f11650,t11650,c11650.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4638 : FifthStrict.CornerKernel.rawCheck f4638 t4638 c4638.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4638 : StrictCut c4638 := physical c4638 f4638 t4638 check4638
theorem check5087 : FifthStrict.CornerKernel.rawCheck f5087 t5087 c5087.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5087 : StrictCut c5087 := physical c5087 f5087 t5087 check5087
theorem check5427 : FifthStrict.CornerKernel.rawCheck f5427 t5427 c5427.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5427 : StrictCut c5427 := physical c5427 f5427 t5427 check5427
theorem check5565 : FifthStrict.CornerKernel.rawCheck f5565 t5565 c5565.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5565 : StrictCut c5565 := physical c5565 f5565 t5565 check5565
theorem check8201 : FifthStrict.CornerKernel.rawCheck f8201 t8201 c8201.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8201 : StrictCut c8201 := physical c8201 f8201 t8201 check8201
theorem check9225 : FifthStrict.CornerKernel.rawCheck f9225 t9225 c9225.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9225 : StrictCut c9225 := physical c9225 f9225 t9225 check9225
theorem check9996 : FifthStrict.CornerKernel.rawCheck f9996 t9996 c9996.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9996 : StrictCut c9996 := physical c9996 f9996 t9996 check9996
theorem check11650 : FifthStrict.CornerKernel.rawCheck f11650 t11650 c11650.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11650 : StrictCut c11650 := physical c11650 f11650 t11650 check11650
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4638
  · exact area5087
  · exact area5427
  · exact area5565
  · exact area8201
  · exact area9225
  · exact area9996
  · exact area11650
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0210
