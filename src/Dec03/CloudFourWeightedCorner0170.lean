import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0170
def c27059 : Cut := ⟨27059,[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-10763603109415486,-10225422953944712),(-4079545190056918,0),(-4305441243766195,-498127662400732)]⟩
def f27059 : AnnotatedLeaf := [⟨⟨8595278415543475,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14124218622915311,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19065156469031480,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20830666097749358,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9442274432688310,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t27059 : CornerProof.Search := (.branch (1,0) .done .done)
def c27150 : Cut := ⟨27150,[(71921417145622478,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-8610882487532389,-8072702332061615),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-3229080932824647,-1076360310941549)]⟩
def f27150 : AnnotatedLeaf := [⟨⟨9970580536048067,[4, 0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨644903505078844,[4, 0, 9, 6, 2, 1, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨11176542050359164,[0, 9, 6, 2, 7, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨15344775835244354,[4, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨34920792111197505,[6, 2, 7, 10, 1, 11, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t27150 : CornerProof.Search := (.branch (1,3) .done .done)
def c27192 : Cut := ⟨27192,[(66026219018932111,75458536021636699),(367860363105478894,371397481981493114),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-12724118025537754,-8610882487532389),(-10878787173485114,-9518938776799475),(-15069044353181680,-13992684042240132),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f27192 : AnnotatedLeaf := [⟨⟨10042990059375276,[0, 9, 2, 7, 1, 11, 8]⟩,(.rotate 3 .terminal)⟩,⟨⟨9744610875506480,[4, 9, 6, 7, 1, 3]⟩,(.cut 2 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨30932916250403833,[0, 6, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18856529125819784,[0, 9, 2, 7, 10, 1, 8, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2480547726822560,[0, 6, 7, 1, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩]
def t27192 : CornerProof.Search := (.branch (0,0) .done .done)
def c27211 : Cut := ⟨27211,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(-8839014578456656,-8499052479285246),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-4079545190056918,0),(-2152720621883098,0)]⟩
def f27211 : AnnotatedLeaf := [⟨⟨15691889026804770,[0, 9, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨22953150583493757,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨1109938502354815,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16019937565058761,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 0 2 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16282678360215831,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t27211 : CornerProof.Search := (.branch (0,3) .done .done)
def c27215 : Cut := ⟨27215,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-8159090380113836,-6799241983428197),(-9687242798473938,-8610882487532389),(-2039772595028460,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f27215 : AnnotatedLeaf := [⟨⟨29165459265207080,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1085589951989084,[6, 2, 7, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨21747829638240507,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16855287041374496,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3203428141116767,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27215 : CornerProof.Search := (.branch (2,3) .done .done)
def c27276 : Cut := ⟨27276,[(0,4716158501352293),(431528502873734856,435065621749749076),(0,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(12916323731298582,15069044353181679),(-5439393586742557,0),(0,6458161865649291)]⟩
def f27276 : AnnotatedLeaf := [⟨⟨39373152736369135,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4822056002493297,[0, 2, 6, 1, 11, 8, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8963561608137187,[6, 1, 4, 8, 12, 0]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2358136502243710,[8, 9, 6, 1, 11]⟩,.terminal⟩,⟨⟨16540687188684605,[8, 9, 6, 1, 7]⟩,.terminal⟩]
def t27276 : CornerProof.Search := (.branch (1,1) .done .done)
def c27337 : Cut := ⟨27337,[(68384298269608258,69563337894946331),(343984810692382908,344869090411386463),(3537118876014220,10611356628042660),(0,679924198342819),(-7534522176590841,-6996342021120067),(-5439393586742557,-1359848396685640),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,0)]⟩
def f27337 : AnnotatedLeaf := [⟨⟨15636265432795730,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10249437361887511,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨25471960628152564,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5791469579493788,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨14908461035598340,[0, 9, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t27337 : CornerProof.Search := (.branch (1,0) .done .done)
def c27354 : Cut := ⟨27354,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(2719696793371278,4079545190056917),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f27354 : AnnotatedLeaf := [⟨⟨20510698458706800,[2, 7, 10, 11, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨1860123411417498,[0, 2, 7, 10, 11, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨9418695962940001,[0, 9, 2, 7, 1, 8, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨19730004147045737,[0, 2, 7, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨20538072057817898,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27354 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c27059,c27150,c27192,c27211,c27215,c27276,c27337,c27354]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27059,t27059,c27059.box),(f27150,t27150,c27150.box),(f27192,t27192,c27192.box),(f27211,t27211,c27211.box),(f27215,t27215,c27215.box),(f27276,t27276,c27276.box),(f27337,t27337,c27337.box),(f27354,t27354,c27354.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27059 : FifthStrict.CornerKernel.rawCheck f27059 t27059 c27059.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27059 : StrictCut c27059 := physical c27059 f27059 t27059 check27059
theorem check27150 : FifthStrict.CornerKernel.rawCheck f27150 t27150 c27150.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27150 : StrictCut c27150 := physical c27150 f27150 t27150 check27150
theorem check27192 : FifthStrict.CornerKernel.rawCheck f27192 t27192 c27192.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27192 : StrictCut c27192 := physical c27192 f27192 t27192 check27192
theorem check27211 : FifthStrict.CornerKernel.rawCheck f27211 t27211 c27211.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27211 : StrictCut c27211 := physical c27211 f27211 t27211 check27211
theorem check27215 : FifthStrict.CornerKernel.rawCheck f27215 t27215 c27215.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27215 : StrictCut c27215 := physical c27215 f27215 t27215 check27215
theorem check27276 : FifthStrict.CornerKernel.rawCheck f27276 t27276 c27276.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27276 : StrictCut c27276 := physical c27276 f27276 t27276 check27276
theorem check27337 : FifthStrict.CornerKernel.rawCheck f27337 t27337 c27337.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27337 : StrictCut c27337 := physical c27337 f27337 t27337 check27337
theorem check27354 : FifthStrict.CornerKernel.rawCheck f27354 t27354 c27354.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27354 : StrictCut c27354 := physical c27354 f27354 t27354 check27354
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27059
  · exact area27150
  · exact area27192
  · exact area27211
  · exact area27215
  · exact area27276
  · exact area27337
  · exact area27354
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0170
