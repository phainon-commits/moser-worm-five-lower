import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0485
def c12964 : Cut := ⟨12964,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-6799241983428197,-5439393586742557),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-2690900777353873,-2152720621883098)]⟩
def f12964 : AnnotatedLeaf := [⟨⟨32878779335642399,[2, 7, 10, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23164441296543133,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16014373405742403,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t12964 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (1,0) .done .done)) .done)
def c13130 : Cut := ⟨13130,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f13130 : AnnotatedLeaf := [⟨⟨31622572997757378,[0, 9, 2, 7, 1, 11, 8, 5]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24478084598520598,[0, 9, 6, 2, 7, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15956936441649958,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t13130 : CornerProof.Search := (.branch (2,3) (.branch (2,0) .done (.branch (2,1) .done .done)) .done)
def c13173 : Cut := ⟨13173,[(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-16318180760227671,-14958332363542032),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f13173 : AnnotatedLeaf := [⟨⟨277804362870363,[4, 7, 0, 9, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨44082457555340307,[4, 7, 0, 9, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27697332119717264,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t13173 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (2,0) .done .done) .done))
def c13175 : Cut := ⟨13175,[(0,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-14958332363542032,-13598483966856393),(9687242798473936,10225422953944710),(-12238635570170754,-10878787173485114),(10225422953944710,10763603109415485),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f13175 : AnnotatedLeaf := [⟨⟨277804362870363,[4, 7, 0, 9, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨44082457555340307,[4, 7, 0, 9, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27697332119717264,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t13175 : CornerProof.Search := (.branch (2,1) .done (.branch (1,1) (.branch (2,0) .done .done) .done))
def c13240 : Cut := ⟨13240,[(9432317002704587,18864634005409174),(134410517288540364,137947636164554584),(7074237752028440,14148475504056880),(0,2719696793371278),(5381801554707742,6458161865649291),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f13240 : AnnotatedLeaf := [⟨⟨27841098404922788,[8, 1, 11, 6, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨24633172572901362,[4, 7, 0, 9, 2, 10, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19583323060103784,[4, 7, 0, 9, 8, 1]⟩,(.rotate 5 .terminal)⟩]
def t13240 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) (.branch (2,0) .done .done) .done))
def c13255 : Cut := ⟨13255,[(14148475504056880,18864634005409174),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-5439393586742557,0),(0,2152720621883097)]⟩
def f13255 : AnnotatedLeaf := [⟨⟨28830896504607326,[0, 2, 8, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11090459238275288,[0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 8 true (.side 5 true) (.cut 0 5 true (.side 5 true) (.cut 2 4 true (.side 1 true) .terminal .terminal) .terminal) .terminal)⟩,⟨⟨32136238295045320,[4, 0, 9, 2, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t13255 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (1,1) .done .done)) .done)
def c13369 : Cut := ⟨13369,[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(10763603109415485,12752281015591538),(-16318180760227671,-13598483966856393),(13186403520088080,15069044353181679),(-2719696793371279,-1359848396685640),(148660581107768,2152720621883097)]⟩
def f13369 : AnnotatedLeaf := [⟨⟨7456030415866077,[4, 6, 0, 9, 7, 10, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨37777627836677857,[4, 0, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨26823935785384001,[5, 2, 10, 1, 8]⟩,.terminal⟩]
def t13369 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))
def c15315 : Cut := ⟨15315,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f15315 : AnnotatedLeaf := [⟨⟨11455983117964522,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨51017269041490958,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,.terminal⟩,⟨⟨9584341878472454,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t15315 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (1,3) .done .done)) .done)
def cuts : List Cut := [c12964,c13130,c13173,c13175,c13240,c13255,c13369,c15315]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12964,t12964,c12964.box),(f13130,t13130,c13130.box),(f13173,t13173,c13173.box),(f13175,t13175,c13175.box),(f13240,t13240,c13240.box),(f13255,t13255,c13255.box),(f13369,t13369,c13369.box),(f15315,t15315,c15315.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12964 : FifthStrict.CornerKernel.rawCheck f12964 t12964 c12964.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12964 : StrictCut c12964 := physical c12964 f12964 t12964 check12964
theorem check13130 : FifthStrict.CornerKernel.rawCheck f13130 t13130 c13130.box = true := check_of_batch batchCheckOK 1 rfl
theorem area13130 : StrictCut c13130 := physical c13130 f13130 t13130 check13130
theorem check13173 : FifthStrict.CornerKernel.rawCheck f13173 t13173 c13173.box = true := check_of_batch batchCheckOK 2 rfl
theorem area13173 : StrictCut c13173 := physical c13173 f13173 t13173 check13173
theorem check13175 : FifthStrict.CornerKernel.rawCheck f13175 t13175 c13175.box = true := check_of_batch batchCheckOK 3 rfl
theorem area13175 : StrictCut c13175 := physical c13175 f13175 t13175 check13175
theorem check13240 : FifthStrict.CornerKernel.rawCheck f13240 t13240 c13240.box = true := check_of_batch batchCheckOK 4 rfl
theorem area13240 : StrictCut c13240 := physical c13240 f13240 t13240 check13240
theorem check13255 : FifthStrict.CornerKernel.rawCheck f13255 t13255 c13255.box = true := check_of_batch batchCheckOK 5 rfl
theorem area13255 : StrictCut c13255 := physical c13255 f13255 t13255 check13255
theorem check13369 : FifthStrict.CornerKernel.rawCheck f13369 t13369 c13369.box = true := check_of_batch batchCheckOK 6 rfl
theorem area13369 : StrictCut c13369 := physical c13369 f13369 t13369 check13369
theorem check15315 : FifthStrict.CornerKernel.rawCheck f15315 t15315 c15315.box = true := check_of_batch batchCheckOK 7 rfl
theorem area15315 : StrictCut c15315 := physical c15315 f15315 t15315 check15315
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12964
  · exact area13130
  · exact area13173
  · exact area13175
  · exact area13240
  · exact area13255
  · exact area13369
  · exact area15315
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0485
