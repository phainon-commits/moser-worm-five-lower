import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0566
def c7659 : Cut := ⟨7659,[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f7659 : AnnotatedLeaf := [⟨⟨465961656359397,[12, 0, 9, 6, 2, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨21529528613557284,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4533507559587994,[0, 6, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨7372232975062474,[12, 0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨38156363233360783,[0, 6, 2, 7, 1, 8, 5, 12]⟩,.terminal⟩]
def t7659 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) .done (.branch (2,3) .done .done)))
def c7696 : Cut := ⟨7696,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f7696 : AnnotatedLeaf := [⟨⟨18594493990943868,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨29471445713393647,[0, 9, 6, 2, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12810757122247602,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨708431137307344,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨10472466074035471,[6, 2, 7, 1, 3, 5, 12, 0]⟩,.terminal⟩]
def t7696 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
def c7911 : Cut := ⟨7911,[(56593902016227524,66026219018932111),(307729342213237151,309497901651244261),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]⟩
def f7911 : AnnotatedLeaf := [⟨⟨4608302914387307,[0, 7, 8, 11, 4, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3370264313571880,[0, 6, 2, 3, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3635533609441000,[0, 2, 8, 11, 5, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨48104668427347487,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12338824773180260,[0, 9, 7, 8, 1, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t7911 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done (.branch (1,0) .done .done)))
def c7949 : Cut := ⟨7949,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(8159090380113834,10878787173485113),(-15069044353181680,-12916323731298583),(0,5439393586742556),(-4305441243766195,0)]⟩
def f7949 : AnnotatedLeaf := [⟨⟨1562540247790040,[0, 9, 2, 8, 11, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2649926667656084,[0, 9, 7, 8, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10599405469881259,[0, 9, 7, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨28852857065196702,[7, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28392864587403850,[0, 9, 7, 8, 11, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t7949 : CornerProof.Search := (.branch (1,0) (.branch (1,3) .done (.branch (1,1) .done .done)) .done)
def c8159 : Cut := ⟨8159,[(66026219018932111,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-8159090380113836,-5439393586742557),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f8159 : AnnotatedLeaf := [⟨⟨6484344143042504,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨26321535206035949,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7629770434035734,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 4 7 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4850742279645726,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨26771201975168020,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t8159 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) (.branch (0,1) .done .done) .done))
def c8256 : Cut := ⟨8256,[(0,9432317002704587),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f8256 : AnnotatedLeaf := [⟨⟨8770716895632430,[0, 9, 2, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨451561595175226,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18064457208290508,[0, 9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13588127633268478,[0, 9, 8, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨31182730705561292,[0, 9, 8, 3, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t8256 : CornerProof.Search := (.branch (2,3) (.branch (1,1) (.branch (2,1) .done .done) .done) .done)
def c8285 : Cut := ⟨8285,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(1768559438007110,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f8285 : AnnotatedLeaf := [⟨⟨13539273665374673,[0, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4836252933785838,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2105481104383712,[0, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17836732873276504,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33739853461107207,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t8285 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))
def c8290 : Cut := ⟨8290,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f8290 : AnnotatedLeaf := [⟨⟨8181003102641771,[0, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4431743726970023,[0, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5654975718412987,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨16073473691351498,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37716397798551654,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t8290 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (0,3) .done .done) .done))
def cuts : List Cut := [c7659,c7696,c7911,c7949,c8159,c8256,c8285,c8290]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7659,t7659,c7659.box),(f7696,t7696,c7696.box),(f7911,t7911,c7911.box),(f7949,t7949,c7949.box),(f8159,t8159,c8159.box),(f8256,t8256,c8256.box),(f8285,t8285,c8285.box),(f8290,t8290,c8290.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7659 : FifthStrict.CornerKernel.rawCheck f7659 t7659 c7659.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7659 : StrictCut c7659 := physical c7659 f7659 t7659 check7659
theorem check7696 : FifthStrict.CornerKernel.rawCheck f7696 t7696 c7696.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7696 : StrictCut c7696 := physical c7696 f7696 t7696 check7696
theorem check7911 : FifthStrict.CornerKernel.rawCheck f7911 t7911 c7911.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7911 : StrictCut c7911 := physical c7911 f7911 t7911 check7911
theorem check7949 : FifthStrict.CornerKernel.rawCheck f7949 t7949 c7949.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7949 : StrictCut c7949 := physical c7949 f7949 t7949 check7949
theorem check8159 : FifthStrict.CornerKernel.rawCheck f8159 t8159 c8159.box = true := check_of_batch batchCheckOK 4 rfl
theorem area8159 : StrictCut c8159 := physical c8159 f8159 t8159 check8159
theorem check8256 : FifthStrict.CornerKernel.rawCheck f8256 t8256 c8256.box = true := check_of_batch batchCheckOK 5 rfl
theorem area8256 : StrictCut c8256 := physical c8256 f8256 t8256 check8256
theorem check8285 : FifthStrict.CornerKernel.rawCheck f8285 t8285 c8285.box = true := check_of_batch batchCheckOK 6 rfl
theorem area8285 : StrictCut c8285 := physical c8285 f8285 t8285 check8285
theorem check8290 : FifthStrict.CornerKernel.rawCheck f8290 t8290 c8290.box = true := check_of_batch batchCheckOK 7 rfl
theorem area8290 : StrictCut c8290 := physical c8290 f8290 t8290 check8290
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7659
  · exact area7696
  · exact area7911
  · exact area7949
  · exact area8159
  · exact area8256
  · exact area8285
  · exact area8290
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0566
