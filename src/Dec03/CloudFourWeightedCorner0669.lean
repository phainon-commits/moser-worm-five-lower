import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0669
def c7935 : Cut := ⟨7935,[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f7935 : AnnotatedLeaf := [⟨⟨22275702459287314,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨41634596306094855,[0, 9, 2, 3, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8147295272545766,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t7935 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done)
def c7937 : Cut := ⟨7937,[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f7937 : AnnotatedLeaf := [⟨⟨22275702459287314,[0, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨41634596306094855,[0, 9, 2, 3, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8147295272545766,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t7937 : CornerProof.Search := (.branch (0,0) (.branch (2,0) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done)
def c8169 : Cut := ⟨8169,[(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f8169 : AnnotatedLeaf := [⟨⟨15381534935978892,[0, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20872349830633231,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨35803709271315811,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t8169 : CornerProof.Search := (.branch (2,1) (.branch (0,1) .done (.branch (1,0) (.branch (0,0) .done .done) .done)) .done)
def c8334 : Cut := ⟨8334,[(66026219018932111,68384298269608258),(337794852659358022,338679132378361577),(0,7074237752028440),(-1359848396685640,-679924198342820),(-5919981710178518,-5381801554707744),(-5439393586742557,0),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f8334 : AnnotatedLeaf := [⟨⟨762571970875712,[0, 9, 2, 7, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21521541050787708,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨49773481016264514,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t8334 : CornerProof.Search := (.branch (1,0) (.branch (0,1) .done (.branch (2,0) .done (.branch (1,3) .done .done))) .done)
def c8387 : Cut := ⟨8387,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-8072702332061615),(-16318180760227671,-14958332363542032),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f8387 : AnnotatedLeaf := [⟨⟨40360429829068662,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26656103128460937,[4, 0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5041061080398335,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t8387 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done (.branch (0,1) .done (.branch (1,1) .done .done))) .done)
def c8403 : Cut := ⟨8403,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f8403 : AnnotatedLeaf := [⟨⟨496409089279336,[6, 2, 10, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9892749769526164,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨61668435179122434,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t8403 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (2,3) .done (.branch (1,1) .done .done))))
def c8469 : Cut := ⟨8469,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-11898673470999344,-11558711371827934),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-1076360310941549,-56501800637020)]⟩
def f8469 : AnnotatedLeaf := [⟨⟨21907692415124907,[2, 7, 1, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨30934055738261893,[9, 6, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨19215845884541134,[9, 6, 2, 1, 4, 12]⟩,.terminal⟩]
def t8469 : CornerProof.Search := (.branch (2,0) .done (.branch (1,1) .done (.branch (2,3) .done (.branch (2,1) .done .done))))
def c8833 : Cut := ⟨8833,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12238635570170754,-11558711371827934),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f8833 : AnnotatedLeaf := [⟨⟨1162381440562546,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨10575057486511161,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨60320155110854227,[2, 7, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t8833 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) .done (.branch (2,3) .done (.branch (1,1) .done .done))))
def cuts : List Cut := [c7935,c7937,c8169,c8334,c8387,c8403,c8469,c8833]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7935,t7935,c7935.box),(f7937,t7937,c7937.box),(f8169,t8169,c8169.box),(f8334,t8334,c8334.box),(f8387,t8387,c8387.box),(f8403,t8403,c8403.box),(f8469,t8469,c8469.box),(f8833,t8833,c8833.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7935 : FifthStrict.CornerKernel.rawCheck f7935 t7935 c7935.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7935 : StrictCut c7935 := physical c7935 f7935 t7935 check7935
theorem check7937 : FifthStrict.CornerKernel.rawCheck f7937 t7937 c7937.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7937 : StrictCut c7937 := physical c7937 f7937 t7937 check7937
theorem check8169 : FifthStrict.CornerKernel.rawCheck f8169 t8169 c8169.box = true := check_of_batch batchCheckOK 2 rfl
theorem area8169 : StrictCut c8169 := physical c8169 f8169 t8169 check8169
theorem check8334 : FifthStrict.CornerKernel.rawCheck f8334 t8334 c8334.box = true := check_of_batch batchCheckOK 3 rfl
theorem area8334 : StrictCut c8334 := physical c8334 f8334 t8334 check8334
theorem check8387 : FifthStrict.CornerKernel.rawCheck f8387 t8387 c8387.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8387 : StrictCut c8387 := physical c8387 f8387 t8387 check8387
theorem check8403 : FifthStrict.CornerKernel.rawCheck f8403 t8403 c8403.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8403 : StrictCut c8403 := physical c8403 f8403 t8403 check8403
theorem check8469 : FifthStrict.CornerKernel.rawCheck f8469 t8469 c8469.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8469 : StrictCut c8469 := physical c8469 f8469 t8469 check8469
theorem check8833 : FifthStrict.CornerKernel.rawCheck f8833 t8833 c8833.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8833 : StrictCut c8833 := physical c8833 f8833 t8833 check8833
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7935
  · exact area7937
  · exact area8169
  · exact area8334
  · exact area8387
  · exact area8403
  · exact area8469
  · exact area8833
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0669
