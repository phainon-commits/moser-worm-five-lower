import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0134
def c31138 : Cut := ⟨31138,[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,3537118876014220),(-2719696793371279,-1359848396685640),(-1614540466412324,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-754569110366671),(-2719696793371279,0),(0,2152720621883097)]⟩
def f31138 : AnnotatedLeaf := [⟨⟨13129699958187754,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2004904339604671,[0, 9, 2, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨24852533182975384,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32070456557160126,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t31138 : CornerProof.Search := (.branch (2,3) .done .done)
def c31205 : Cut := ⟨31205,[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(0,1359848396685639),(-4305441243766195,-3767261088295421),(-4079545190056918,-2719696793371279),(-5919981710178518,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f31205 : AnnotatedLeaf := [⟨⟨14198867278118522,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16543070870438450,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨16543317163295118,[2, 7, 10, 1, 3, 5, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨24772338726075844,[0, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t31205 : CornerProof.Search := (.branch (1,1) .done .done)
def c31259 : Cut := ⟨31259,[(62489100142917890,63668139768255964),(336026293221350912,336910572940354467),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-4843621399236970,-4305441243766195),(-1359848396685640,-679924198342820),(-5381801554707744,-4843621399236970),(0,1359848396685639),(-2152720621883098,0)]⟩
def f31259 : AnnotatedLeaf := [⟨⟨8085932754845323,[0, 2, 7, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨14353152732875617,[0, 9, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨30436084832062249,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19182423718144744,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31259 : CornerProof.Search := (.branch (2,0) .done .done)
def c31289 : Cut := ⟨31289,[(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,-2152720621883098),(0,1359848396685639),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-2152720621883098,0)]⟩
def f31289 : AnnotatedLeaf := [⟨⟨9409470068887355,[0, 9, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22366062610153281,[0, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7469713936801097,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32812347422086200,[0, 9, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31289 : CornerProof.Search := (.branch (0,1) .done .done)
def c31364 : Cut := ⟨31364,[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-5381801554707744,-4843621399236970),(1359848396685639,2719696793371278),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f31364 : AnnotatedLeaf := [⟨⟨21170211208631270,[0, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12716101762316222,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18699924267026928,[0, 9, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19471356799953514,[0, 9, 2, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t31364 : CornerProof.Search := (.branch (1,0) .done .done)
def c31381 : Cut := ⟨31381,[(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11301783264886261,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f31381 : AnnotatedLeaf := [⟨⟨17785266313195666,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨953567253171891,[0, 9, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24470205172670145,[0, 9, 6, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28848555298890231,[0, 9, 6, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31381 : CornerProof.Search := (.branch (0,3) .done .done)
def c31396 : Cut := ⟨31396,[(64847179393594037,66026219018932111),(316572139403272702,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-8072702332061615),(8159090380113834,10878787173485113),(-13454503886769358,-12916323731298583),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f31396 : AnnotatedLeaf := [⟨⟨16487613528083939,[0, 9, 6, 7, 10, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨24242274969109975,[7, 1, 5, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨18493815985245204,[0, 6, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12833889555488816,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t31396 : CornerProof.Search := (.branch (1,0) .done .done)
def c31403 : Cut := ⟨31403,[(66026219018932111,70742377520284405),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(8159090380113834,9518938776799473),(-13454503886769358,-12916323731298583),(1359848396685639,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f31403 : AnnotatedLeaf := [⟨⟨33141907584219870,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2615966355931573,[0, 9, 6, 2, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13707377475024102,[0, 9, 6, 7, 10, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨22592342622752389,[0, 9, 6, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t31403 : CornerProof.Search := (.branch (1,0) .done .done)
def cuts : List Cut := [c31138,c31205,c31259,c31289,c31364,c31381,c31396,c31403]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31138,t31138,c31138.box),(f31205,t31205,c31205.box),(f31259,t31259,c31259.box),(f31289,t31289,c31289.box),(f31364,t31364,c31364.box),(f31381,t31381,c31381.box),(f31396,t31396,c31396.box),(f31403,t31403,c31403.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31138 : FifthStrict.CornerKernel.rawCheck f31138 t31138 c31138.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31138 : StrictCut c31138 := physical c31138 f31138 t31138 check31138
theorem check31205 : FifthStrict.CornerKernel.rawCheck f31205 t31205 c31205.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31205 : StrictCut c31205 := physical c31205 f31205 t31205 check31205
theorem check31259 : FifthStrict.CornerKernel.rawCheck f31259 t31259 c31259.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31259 : StrictCut c31259 := physical c31259 f31259 t31259 check31259
theorem check31289 : FifthStrict.CornerKernel.rawCheck f31289 t31289 c31289.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31289 : StrictCut c31289 := physical c31289 f31289 t31289 check31289
theorem check31364 : FifthStrict.CornerKernel.rawCheck f31364 t31364 c31364.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31364 : StrictCut c31364 := physical c31364 f31364 t31364 check31364
theorem check31381 : FifthStrict.CornerKernel.rawCheck f31381 t31381 c31381.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31381 : StrictCut c31381 := physical c31381 f31381 t31381 check31381
theorem check31396 : FifthStrict.CornerKernel.rawCheck f31396 t31396 c31396.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31396 : StrictCut c31396 := physical c31396 f31396 t31396 check31396
theorem check31403 : FifthStrict.CornerKernel.rawCheck f31403 t31403 c31403.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31403 : StrictCut c31403 := physical c31403 f31403 t31403 check31403
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31138
  · exact area31205
  · exact area31259
  · exact area31289
  · exact area31364
  · exact area31381
  · exact area31396
  · exact area31403
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0134
