import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0533
def c17549 : Cut := ⟨17549,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]⟩
def f17549 : AnnotatedLeaf := [⟨⟨21819133870132768,[0, 6, 2, 7, 12, 1, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25132294702157412,[0, 6, 2, 1, 9, 8, 4, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3607188673962270,[0, 6, 2, 7, 12, 1, 9, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21498976791675484,[0, 6, 2, 12, 1, 9, 8, 4, 10]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t17549 : CornerProof.Search := (.branch (1,3) (.branch (1,0) .done (.branch (2,1) .done .done)) .done)
def c17576 : Cut := ⟨17576,[(61310060517579817,66026219018932111),(353711887601422013,360786125353450453),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-14520692547736512,-12916323731298583),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f17576 : AnnotatedLeaf := [⟨⟨17962240845016728,[0, 9, 6, 2, 1, 11, 8]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19224158035459632,[2, 10, 1, 0, 9, 6]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨5804737189787491,[0, 2, 7, 1, 11, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29066457967664084,[4, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t17576 : CornerProof.Search := (.branch (1,0) .done (.branch (0,1) .done (.branch (1,1) .done .done)))
def c17638 : Cut := ⟨17638,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,14148475504056880),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f17638 : AnnotatedLeaf := [⟨⟨17595476499985624,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨35433064066222600,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14073309946800824,[0, 9, 6, 2, 7, 1, 11, 3, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4955743524918886,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩]
def t17638 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (2,3) .done .done) .done))
def c17654 : Cut := ⟨17654,[(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,14148475504056880),(-16998104958570491,-16318180760227671),(-9149062643003164,-8610882487532389),(-16318180760227671,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f17654 : AnnotatedLeaf := [⟨⟨26692954462915844,[2, 7, 1, 3, 4, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨9646243828906206,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨24126338839931373,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11592056906174510,[0, 6, 2, 7, 1, 11, 8, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t17654 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c17655 : Cut := ⟨17655,[(74279496396298625,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,14148475504056880),(-16318180760227671,-15638256561884852),(-9149062643003164,-8610882487532389),(-16318180760227671,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f17655 : AnnotatedLeaf := [⟨⟨31080019883077224,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨28344865294632929,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨440886406733695,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 3 true (.side 2 true) .terminal (.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal)))⟩,⟨⟨12191822453484087,[0, 9, 6, 2, 7, 10, 1, 11, 3, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t17655 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c17778 : Cut := ⟨17778,[(66026219018932111,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-3229080932824647,0)]⟩
def f17778 : AnnotatedLeaf := [⟨⟨24868330033896678,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9570533933227406,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17435661763448940,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨20183068307354910,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t17778 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) (.branch (0,3) .done .done) .done))
def c17878 : Cut := ⟨17878,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(0,3537118876014220),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(0,8159090380113834),(-12916323731298583,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]⟩
def f17878 : AnnotatedLeaf := [⟨⟨9195943818087396,[0, 9, 2, 7, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29911688645812584,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨5298030134067821,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨27651931439960133,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t17878 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (1,1) .done .done)))
def c18049 : Cut := ⟨18049,[(16506554754733027,18864634005409174),(155633230544625685,169781706048682566),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def f18049 : AnnotatedLeaf := [⟨⟨24467807480696341,[9, 8, 1, 11, 4]⟩,.terminal⟩,⟨⟨19020222957676720,[8, 10, 1, 4, 7, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5129766145516612,[2, 10, 1, 6, 7, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23439797454038261,[2, 3, 1, 6, 7, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩]
def t18049 : CornerProof.Search := (.branch (1,0) .done (.branch (1,3) (.branch (2,3) .done .done) .done))
def cuts : List Cut := [c17549,c17576,c17638,c17654,c17655,c17778,c17878,c18049]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17549,t17549,c17549.box),(f17576,t17576,c17576.box),(f17638,t17638,c17638.box),(f17654,t17654,c17654.box),(f17655,t17655,c17655.box),(f17778,t17778,c17778.box),(f17878,t17878,c17878.box),(f18049,t18049,c18049.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17549 : FifthStrict.CornerKernel.rawCheck f17549 t17549 c17549.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17549 : StrictCut c17549 := physical c17549 f17549 t17549 check17549
theorem check17576 : FifthStrict.CornerKernel.rawCheck f17576 t17576 c17576.box = true := check_of_batch batchCheckOK 1 rfl
theorem area17576 : StrictCut c17576 := physical c17576 f17576 t17576 check17576
theorem check17638 : FifthStrict.CornerKernel.rawCheck f17638 t17638 c17638.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17638 : StrictCut c17638 := physical c17638 f17638 t17638 check17638
theorem check17654 : FifthStrict.CornerKernel.rawCheck f17654 t17654 c17654.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17654 : StrictCut c17654 := physical c17654 f17654 t17654 check17654
theorem check17655 : FifthStrict.CornerKernel.rawCheck f17655 t17655 c17655.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17655 : StrictCut c17655 := physical c17655 f17655 t17655 check17655
theorem check17778 : FifthStrict.CornerKernel.rawCheck f17778 t17778 c17778.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17778 : StrictCut c17778 := physical c17778 f17778 t17778 check17778
theorem check17878 : FifthStrict.CornerKernel.rawCheck f17878 t17878 c17878.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17878 : StrictCut c17878 := physical c17878 f17878 t17878 check17878
theorem check18049 : FifthStrict.CornerKernel.rawCheck f18049 t18049 c18049.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18049 : StrictCut c18049 := physical c18049 f18049 t18049 check18049
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17549
  · exact area17576
  · exact area17638
  · exact area17654
  · exact area17655
  · exact area17778
  · exact area17878
  · exact area18049
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0533
