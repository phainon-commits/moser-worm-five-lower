import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0707
def c18351 : Cut := ⟨18351,[(61310060517579817,66026219018932111),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-5381801554707744,-4843621399236970),(-10878787173485114,-5439393586742557),(-7534522176590841,-4305441243766195),(-2719696793371279,0),(-2152720621883098,-1076360310941549)]⟩
def f18351 : AnnotatedLeaf := [⟨⟨34620985826678788,[2, 7, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3410420353404554,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨24959957797088631,[2, 7, 10, 1, 11, 5, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9066230060755961,[2, 7, 10, 1, 5, 0, 6]⟩,(.rotate 4 .terminal)⟩]
def t18351 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) (.branch (2,3) .done .done) .done)))
def c18419 : Cut := ⟨18419,[(4716158501352293,9432317002704587),(314803579965265592,316572139403272702),(0,10611356628042660),(-17678029156913310,-16318180760227671),(10763603109415485,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]⟩
def f18419 : AnnotatedLeaf := [⟨⟨14720962002673342,[0, 7, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7513208621138331,[4, 9, 7, 10, 1]⟩,.terminal⟩,⟨⟨4952619246800846,[5, 9, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨44870804167315416,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t18419 : CornerProof.Search := (.branch (2,0) (.branch (0,3) (.branch (1,0) (.branch (1,1) .done .done) .done) .done) .done)
def c18458 : Cut := ⟨18458,[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(679924198342819,1359848396685639),(-4305441243766195,-3229080932824647),(-4079545190056918,-2719696793371279),(-4305441243766195,-2313594244604353),(-2039772595028460,-1359848396685640),(-1076360310941549,0)]⟩
def f18458 : AnnotatedLeaf := [⟨⟨9478086615101509,[0, 9, 2, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28148323495002545,[0, 9, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4011132084970310,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨30420051842853570,[0, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t18458 : CornerProof.Search := (.branch (1,3) (.branch (2,1) (.branch (0,3) .done (.branch (2,0) .done .done)) .done) .done)
def c18524 : Cut := ⟨18524,[(63668139768255964,66026219018932111),(311266461089251372,318340698841279812),(3537118876014220,5305678314021330),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(6799241983428195,10878787173485113),(-11839963420357035,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f18524 : AnnotatedLeaf := [⟨⟨19632654213017962,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18677028777831940,[0, 9, 6, 7, 1, 3, 4, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨26816658715778769,[0, 2, 10, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨6931252331299263,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18524 : CornerProof.Search := (.branch (0,1) (.branch (2,0) .done (.branch (2,3) .done (.branch (0,0) .done .done))) .done)
def c18615 : Cut := ⟨18615,[(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f18615 : AnnotatedLeaf := [⟨⟨42600972114293986,[0, 9, 2, 7, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4333282708502097,[0, 9, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23636406264064168,[0, 9, 2, 10, 1, 8, 5, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1486932951067682,[0, 9, 6, 2, 7, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t18615 : CornerProof.Search := (.branch (1,0) (.branch (2,1) .done (.branch (2,0) .done (.branch (0,3) .done .done))) .done)
def c18904 : Cut := ⟨18904,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,10611356628042660),(14958332363542030,16318180760227669),(-9687242798473938,-9149062643003164),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(1359848396685639,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f18904 : AnnotatedLeaf := [⟨⟨8259132053458682,[0, 9, 2, 7, 11, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨5860269461357000,[0, 2, 7, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11444701731885035,[0, 6, 2, 7, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨46493490791227217,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t18904 : CornerProof.Search := (.branch (1,3) .done (.branch (0,1) .done (.branch (1,0) (.branch (0,3) .done .done) .done)))
def c19137 : Cut := ⟨19137,[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(2152720621883097,3229080932824645),(-2719696793371279,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def f19137 : AnnotatedLeaf := [⟨⟨9204241529066998,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10652954627892026,[0, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8700955840473129,[0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨43499442040495781,[0, 2, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t19137 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) (.branch (1,3) .done (.branch (2,1) .done .done)) .done))
def c19139 : Cut := ⟨19139,[(16506554754733027,17685594380071100),(127336279536511924,134410517288540364),(0,7074237752028440),(0,5439393586742556),(3229080932824645,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def f19139 : AnnotatedLeaf := [⟨⟨9204241529066998,[0, 8, 5, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10652954627892026,[0, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8700955840473129,[0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨43499442040495781,[0, 2, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t19139 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) (.branch (1,3) .done (.branch (2,1) .done .done)) .done))
def cuts : List Cut := [c18351,c18419,c18458,c18524,c18615,c18904,c19137,c19139]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18351,t18351,c18351.box),(f18419,t18419,c18419.box),(f18458,t18458,c18458.box),(f18524,t18524,c18524.box),(f18615,t18615,c18615.box),(f18904,t18904,c18904.box),(f19137,t19137,c19137.box),(f19139,t19139,c19139.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18351 : FifthStrict.CornerKernel.rawCheck f18351 t18351 c18351.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18351 : StrictCut c18351 := physical c18351 f18351 t18351 check18351
theorem check18419 : FifthStrict.CornerKernel.rawCheck f18419 t18419 c18419.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18419 : StrictCut c18419 := physical c18419 f18419 t18419 check18419
theorem check18458 : FifthStrict.CornerKernel.rawCheck f18458 t18458 c18458.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18458 : StrictCut c18458 := physical c18458 f18458 t18458 check18458
theorem check18524 : FifthStrict.CornerKernel.rawCheck f18524 t18524 c18524.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18524 : StrictCut c18524 := physical c18524 f18524 t18524 check18524
theorem check18615 : FifthStrict.CornerKernel.rawCheck f18615 t18615 c18615.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18615 : StrictCut c18615 := physical c18615 f18615 t18615 check18615
theorem check18904 : FifthStrict.CornerKernel.rawCheck f18904 t18904 c18904.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18904 : StrictCut c18904 := physical c18904 f18904 t18904 check18904
theorem check19137 : FifthStrict.CornerKernel.rawCheck f19137 t19137 c19137.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19137 : StrictCut c19137 := physical c19137 f19137 t19137 check19137
theorem check19139 : FifthStrict.CornerKernel.rawCheck f19139 t19139 c19139.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19139 : StrictCut c19139 := physical c19139 f19139 t19139 check19139
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18351
  · exact area18419
  · exact area18458
  · exact area18524
  · exact area18615
  · exact area18904
  · exact area19137
  · exact area19139
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0707
