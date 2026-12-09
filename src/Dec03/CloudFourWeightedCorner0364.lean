import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0364
def c33715 : Cut := ⟨33715,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f33715 : AnnotatedLeaf := [⟨⟨9674593890148706,[0, 9, 2, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37957562892707530,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18589437944332447,[0, 9, 6, 2, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5835999310739251,[0, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t33715 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done .done) .done)
def c33786 : Cut := ⟨33786,[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,14148475504056880),(-2719696793371279,0),(-3767261088295421,-3229080932824647),(0,2719696793371278),(-8296369824531283,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33786 : AnnotatedLeaf := [⟨⟨27816947193600119,[0, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6087757507572127,[0, 9, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨32564875742918821,[0, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5588013593836868,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t33786 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def c33792 : Cut := ⟨33792,[(56593902016227524,66026219018932111),(339563412097365133,346637649849393573),(0,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4419507289228328,-4079545190056918),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33792 : AnnotatedLeaf := [⟨⟨19143184702396981,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8401147915731853,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27498628792027882,[0, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17014632627771218,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t33792 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done .done) .done)
def c33814 : Cut := ⟨33814,[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(1359848396685639,2719696793371278),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f33814 : AnnotatedLeaf := [⟨⟨12730271960241375,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨23235674479647673,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6407232783162382,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨29684414814876505,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t33814 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done .done) .done)
def c33835 : Cut := ⟨33835,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f33835 : AnnotatedLeaf := [⟨⟨10904929524486885,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30542282161233842,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨24273595955280065,[0, 9, 6, 2, 1, 11, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6336786396927142,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33835 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done .done) .done)
def c33937 : Cut := ⟨33937,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-10763603109415486,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f33937 : AnnotatedLeaf := [⟨⟨2883896378460543,[0, 9, 6, 2, 1, 11, 8, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 1 3 true (.side 2 true) .terminal (.cut 3 5 true (.side 9 true) .terminal .terminal)) .terminal)⟩,⟨⟨33354226005628565,[2, 7, 1, 12, 0, 9, 6]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17581463081789621,[0, 9, 2, 1, 8, 5, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18238008572049204,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩]
def t33937 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) .done .done))
def c34229 : Cut := ⟨34229,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def f34229 : AnnotatedLeaf := [⟨⟨24178651356166216,[2, 3, 1, 11, 4, 7, 9]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨9695719005318212,[2, 5, 1, 4, 7, 9]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19021181737002766,[9, 8, 10, 1, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19162041939440740,[0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t34229 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) .done .done))
def c34231 : Cut := ⟨34231,[(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]⟩
def f34231 : AnnotatedLeaf := [⟨⟨29097415855617816,[9, 2, 3, 1, 4, 7, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨18681070541662092,[9, 2, 10, 1, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16977842741429392,[9, 2, 1, 4, 0]⟩,.terminal⟩,⟨⟨7301264899218633,[9, 8, 1, 4, 0]⟩,.terminal⟩]
def t34231 : CornerProof.Search := (.branch (2,1) .done (.branch (0,0) .done .done))
def cuts : List Cut := [c33715,c33786,c33792,c33814,c33835,c33937,c34229,c34231]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33715,t33715,c33715.box),(f33786,t33786,c33786.box),(f33792,t33792,c33792.box),(f33814,t33814,c33814.box),(f33835,t33835,c33835.box),(f33937,t33937,c33937.box),(f34229,t34229,c34229.box),(f34231,t34231,c34231.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33715 : FifthStrict.CornerKernel.rawCheck f33715 t33715 c33715.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33715 : StrictCut c33715 := physical c33715 f33715 t33715 check33715
theorem check33786 : FifthStrict.CornerKernel.rawCheck f33786 t33786 c33786.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33786 : StrictCut c33786 := physical c33786 f33786 t33786 check33786
theorem check33792 : FifthStrict.CornerKernel.rawCheck f33792 t33792 c33792.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33792 : StrictCut c33792 := physical c33792 f33792 t33792 check33792
theorem check33814 : FifthStrict.CornerKernel.rawCheck f33814 t33814 c33814.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33814 : StrictCut c33814 := physical c33814 f33814 t33814 check33814
theorem check33835 : FifthStrict.CornerKernel.rawCheck f33835 t33835 c33835.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33835 : StrictCut c33835 := physical c33835 f33835 t33835 check33835
theorem check33937 : FifthStrict.CornerKernel.rawCheck f33937 t33937 c33937.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33937 : StrictCut c33937 := physical c33937 f33937 t33937 check33937
theorem check34229 : FifthStrict.CornerKernel.rawCheck f34229 t34229 c34229.box = true := check_of_batch batchCheckOK 6 rfl
theorem area34229 : StrictCut c34229 := physical c34229 f34229 t34229 check34229
theorem check34231 : FifthStrict.CornerKernel.rawCheck f34231 t34231 c34231.box = true := check_of_batch batchCheckOK 7 rfl
theorem area34231 : StrictCut c34231 := physical c34231 f34231 t34231 check34231
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33715
  · exact area33786
  · exact area33792
  · exact area33814
  · exact area33835
  · exact area33937
  · exact area34229
  · exact area34231
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0364
