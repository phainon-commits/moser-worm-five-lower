import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0879
def c29800 : Cut := ⟨29800,[(66026219018932111,75458536021636699),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(12238635570170752,16318180760227669),(-10763603109415486,-8610882487532389),(8159090380113834,9518938776799473),(-13992684042240132,-13454503886769358),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f29800 : AnnotatedLeaf := [⟨⟨10009658440149087,[2, 10, 11, 5, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨3030213931810360,[0, 9, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨40559790813357666,[7, 8, 10, 11, 5, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨1911192499898430,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16546738352712390,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t29800 : CornerProof.Search := (.branch (2,3) (.branch (2,1) .done (.branch (0,1) .done (.branch (1,3) .done (.branch (2,0) .done .done)))) .done)
def c30856 : Cut := ⟨30856,[(61310060517579817,63668139768255964),(206921454246831877,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6119317785085375,6799241983428195),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f30856 : AnnotatedLeaf := [⟨⟨771808744853249,[0, 9, 8, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨24242894424003024,[0, 9, 7, 2, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18152551345844214,[8, 10, 3, 6, 12, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27259101728640705,[0, 9, 7, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1631237794586741,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t30856 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (0,0) (.branch (2,0) .done (.branch (0,3) .done .done)) .done)))
def c30910 : Cut := ⟨30910,[(61310060517579817,66026219018932111),(214879971717863873,215764251436867428),(3537118876014220,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6996342021120067),(6799241983428195,9518938776799473),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f30910 : AnnotatedLeaf := [⟨⟨1861394797468098,[0, 9, 2, 8, 3, 5, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18170403434917283,[0, 9, 2, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨6974887311815724,[0, 9, 7, 2, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨40132273548910674,[0, 9, 7, 2, 8, 10, 3, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨4918634944816155,[0, 7, 2, 8, 1, 11, 5, 6, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t30910 : CornerProof.Search := (.branch (1,0) (.branch (0,3) (.branch (2,0) .done (.branch (2,1) (.branch (2,3) .done .done) .done)) .done) .done)
def c30946 : Cut := ⟨30946,[(4716158501352293,9432317002704587),(141484755040568805,162707468296654125),(14148475504056880,17685594380071100),(16318180760227669,21757574346970226),(8610882487532388,10763603109415485),(10878787173485113,21757574346970226),(12916323731298582,17221764975064777),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291)]⟩
def f30946 : AnnotatedLeaf := [⟨⟨11634242603892694,[0, 9, 2, 1, 11, 6, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6619899249370179,[0, 9, 2, 3, 11, 6, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19945789495422168,[4, 0, 9, 8, 1, 11]⟩,.terminal⟩,⟨⟨22660171323371590,[0, 9, 8, 3, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11197491365871302,[2, 1, 5, 6, 7, 12, 0]⟩,.terminal⟩]
def t30946 : CornerProof.Search := (.branch (1,3) (.branch (2,3) (.branch (2,0) (.branch (0,3) (.branch (1,0) .done .done) .done) .done) .done) .done)
def c31032 : Cut := ⟨31032,[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f31032 : AnnotatedLeaf := [⟨⟨12883187109931518,[4, 0, 9, 2, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨27312225568585923,[2, 7, 10, 1, 3, 4, 0, 9]⟩,(.rotate 4 .terminal)⟩,⟨⟨20202935286424039,[2, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9287587891163932,[4, 0, 9, 6, 2, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2371658181822522,[2, 1, 11, 5, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t31032 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) (.branch (0,1) (.branch (2,0) .done (.branch (2,3) .done .done)) .done) .done))
def c31044 : Cut := ⟨31044,[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f31044 : AnnotatedLeaf := [⟨⟨16048436847932419,[2, 10, 1, 3, 5, 12, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15051441922988754,[2, 7, 10, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8388501880023144,[0, 6, 2, 1, 3, 8, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨28119781898560197,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4449431488423419,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t31044 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done (.branch (0,1) (.branch (0,3) (.branch (2,1) .done .done) .done) .done)))
def c31239 : Cut := ⟨31239,[(60131020892241743,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31239 : AnnotatedLeaf := [⟨⟨34339568496043362,[0, 2, 10, 1, 11, 5]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2279184869953798,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨21561140157476064,[0, 2, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨8936229225969878,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4941471288484832,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t31239 : CornerProof.Search := (.branch (2,0) (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done (.branch (0,0) .done .done)) .done)) .done)
def c31299 : Cut := ⟨31299,[(58951981266903670,61310060517579817),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-2152720621883098,0)]⟩
def f31299 : AnnotatedLeaf := [⟨⟨13453918936674875,[0, 9, 6, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8708942721606191,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨25732270539258661,[7, 10, 11, 5, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨18160430591834867,[7, 1, 5, 12, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨6002031248553339,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩]
def t31299 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (0,0) (.branch (2,3) .done (.branch (2,0) .done .done)) .done)))
def cuts : List Cut := [c29800,c30856,c30910,c30946,c31032,c31044,c31239,c31299]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29800,t29800,c29800.box),(f30856,t30856,c30856.box),(f30910,t30910,c30910.box),(f30946,t30946,c30946.box),(f31032,t31032,c31032.box),(f31044,t31044,c31044.box),(f31239,t31239,c31239.box),(f31299,t31299,c31299.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29800 : FifthStrict.CornerKernel.rawCheck f29800 t29800 c29800.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29800 : StrictCut c29800 := physical c29800 f29800 t29800 check29800
theorem check30856 : FifthStrict.CornerKernel.rawCheck f30856 t30856 c30856.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30856 : StrictCut c30856 := physical c30856 f30856 t30856 check30856
theorem check30910 : FifthStrict.CornerKernel.rawCheck f30910 t30910 c30910.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30910 : StrictCut c30910 := physical c30910 f30910 t30910 check30910
theorem check30946 : FifthStrict.CornerKernel.rawCheck f30946 t30946 c30946.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30946 : StrictCut c30946 := physical c30946 f30946 t30946 check30946
theorem check31032 : FifthStrict.CornerKernel.rawCheck f31032 t31032 c31032.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31032 : StrictCut c31032 := physical c31032 f31032 t31032 check31032
theorem check31044 : FifthStrict.CornerKernel.rawCheck f31044 t31044 c31044.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31044 : StrictCut c31044 := physical c31044 f31044 t31044 check31044
theorem check31239 : FifthStrict.CornerKernel.rawCheck f31239 t31239 c31239.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31239 : StrictCut c31239 := physical c31239 f31239 t31239 check31239
theorem check31299 : FifthStrict.CornerKernel.rawCheck f31299 t31299 c31299.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31299 : StrictCut c31299 := physical c31299 f31299 t31299 check31299
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29800
  · exact area30856
  · exact area30910
  · exact area30946
  · exact area31032
  · exact area31044
  · exact area31239
  · exact area31299
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0879
