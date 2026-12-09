import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0545
def c26610 : Cut := ⟨26610,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-6458161865649292,-2152720621883098),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f26610 : AnnotatedLeaf := [⟨⟨3348821342680479,[0, 9, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30804558833164973,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18123414947905123,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19780798914177359,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26610 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) (.branch (1,0) .done .done) .done))
def c26711 : Cut := ⟨26711,[(4716158501352293,9432317002704587),(313035020527258482,313477160386760259),(3537118876014220,7074237752028440),(-16998104958570491,-16658142859399081),(10763603109415485,12916323731298582),(-11558711371827934,-10878787173485114),(15069044353181679,16431808380266079),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f26711 : AnnotatedLeaf := [⟨⟨29943321929595234,[5, 0, 2, 7, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3916056417104039,[5, 12, 9, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨23802045871749094,[5, 12, 9, 7, 10, 1, 8]⟩,(.rotate 6 .terminal)⟩,⟨⟨14396169819479568,[4, 0, 7, 1, 11]⟩,.terminal⟩]
def t26711 : CornerProof.Search := (.branch (2,3) (.branch (1,1) (.branch (0,3) .done .done) .done) .done)
def c26725 : Cut := ⟨26725,[(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(0,2152720621883097),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f26725 : AnnotatedLeaf := [⟨⟨12983231139934606,[4, 0, 9, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨8659956222428052,[5, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨33173702820300215,[2, 10, 1, 11, 4, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17240703855265061,[2, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t26725 : CornerProof.Search := (.branch (0,1) (.branch (2,1) .done (.branch (1,3) .done .done)) .done)
def c26779 : Cut := ⟨26779,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f26779 : AnnotatedLeaf := [⟨⟨18658080061881133,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18836035729902615,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨27245668923334445,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7317809322809741,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t26779 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done (.branch (0,1) .done .done)))
def c26782 : Cut := ⟨26782,[(64847179393594037,66026219018932111),(338679132378361577,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6996342021120067,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f26782 : AnnotatedLeaf := [⟨⟨9941377178451564,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3947803696000457,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨619467606729020,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨57548945556746894,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26782 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c26826 : Cut := ⟨26826,[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(0,14148475504056880),(679924198342819,1359848396685639),(-3229080932824647,-2690900777353873),(-5439393586742557,0),(-4305441243766195,-2201966943376438),(0,5439393586742556),(-4305441243766195,0)]⟩
def f26826 : AnnotatedLeaf := [⟨⟨14548128692839234,[0, 6, 2, 1, 3, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨17135587263129552,[0, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨14068565660736057,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨26305312421223091,[0, 6, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t26826 : CornerProof.Search := (.branch (0,3) (.branch (0,1) (.branch (1,0) .done .done) .done) .done)
def c26828 : Cut := ⟨26828,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,10611356628042660),(0,1359848396685639),(-5381801554707744,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]⟩
def f26828 : AnnotatedLeaf := [⟨⟨3103559198083960,[0, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10436559126408025,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨28663870460391923,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨29853605253044025,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26828 : CornerProof.Search := (.branch (2,0) (.branch (0,3) (.branch (0,1) .done .done) .done) .done)
def c26918 : Cut := ⟨26918,[(61310060517579817,63668139768255964),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10198862975142293,10878787173485113),(-6458161865649292,-5919981710178518),(4419507289228326,4759469388399736),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f26918 : AnnotatedLeaf := [⟨⟨15222353009392864,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨13579592267139497,[0, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨21398133918201660,[0, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21857514843193912,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t26918 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
def cuts : List Cut := [c26610,c26711,c26725,c26779,c26782,c26826,c26828,c26918]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26610,t26610,c26610.box),(f26711,t26711,c26711.box),(f26725,t26725,c26725.box),(f26779,t26779,c26779.box),(f26782,t26782,c26782.box),(f26826,t26826,c26826.box),(f26828,t26828,c26828.box),(f26918,t26918,c26918.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26610 : FifthStrict.CornerKernel.rawCheck f26610 t26610 c26610.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26610 : StrictCut c26610 := physical c26610 f26610 t26610 check26610
theorem check26711 : FifthStrict.CornerKernel.rawCheck f26711 t26711 c26711.box = true := check_of_batch batchCheckOK 1 rfl
theorem area26711 : StrictCut c26711 := physical c26711 f26711 t26711 check26711
theorem check26725 : FifthStrict.CornerKernel.rawCheck f26725 t26725 c26725.box = true := check_of_batch batchCheckOK 2 rfl
theorem area26725 : StrictCut c26725 := physical c26725 f26725 t26725 check26725
theorem check26779 : FifthStrict.CornerKernel.rawCheck f26779 t26779 c26779.box = true := check_of_batch batchCheckOK 3 rfl
theorem area26779 : StrictCut c26779 := physical c26779 f26779 t26779 check26779
theorem check26782 : FifthStrict.CornerKernel.rawCheck f26782 t26782 c26782.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26782 : StrictCut c26782 := physical c26782 f26782 t26782 check26782
theorem check26826 : FifthStrict.CornerKernel.rawCheck f26826 t26826 c26826.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26826 : StrictCut c26826 := physical c26826 f26826 t26826 check26826
theorem check26828 : FifthStrict.CornerKernel.rawCheck f26828 t26828 c26828.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26828 : StrictCut c26828 := physical c26828 f26828 t26828 check26828
theorem check26918 : FifthStrict.CornerKernel.rawCheck f26918 t26918 c26918.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26918 : StrictCut c26918 := physical c26918 f26918 t26918 check26918
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26610
  · exact area26711
  · exact area26725
  · exact area26779
  · exact area26782
  · exact area26826
  · exact area26828
  · exact area26918
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0545
