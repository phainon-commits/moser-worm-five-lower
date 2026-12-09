import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0267
def c10687 : Cut := ⟨10687,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-8346936241147399,-6458161865649292),(-21757574346970227,-16318180760227671),(-11934118196182633,-8610882487532389),(-10878787173485114,-5439393586742557),(0,2152720621883097)]⟩
def f10687 : AnnotatedLeaf := [⟨⟨41211817756570109,[2, 1, 6, 10, 11]⟩,.terminal⟩,⟨⟨12557821204174014,[8, 12, 1, 4, 11, 7]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18287955077183812,[8, 5, 1, 4, 11]⟩,.terminal⟩]
def t10687 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) .done .done))
def c10698 : Cut := ⟨10698,[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(1768559438007110,3537118876014220),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]⟩
def f10698 : AnnotatedLeaf := [⟨⟨36434799948513137,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13381451118681622,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22241342970733175,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t10698 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done .done))
def c10705 : Cut := ⟨10705,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-2719696793371279,0),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-6458161865649292,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]⟩
def f10705 : AnnotatedLeaf := [⟨⟨36434799948513137,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13381451118681622,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22241342970733175,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t10705 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done .done))
def c10767 : Cut := ⟨10767,[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f10767 : AnnotatedLeaf := [⟨⟨16986889445232556,[5, 0, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨22632301031236919,[5, 9, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32438403561458460,[4, 0, 2, 7, 1, 11]⟩,(.rotate 1 .terminal)⟩]
def t10767 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def c10824 : Cut := ⟨10824,[(58951981266903670,61310060517579817),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f10824 : AnnotatedLeaf := [⟨⟨35616861840305237,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12890292853394787,[0, 9, 2, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨23550439344227911,[0, 2, 10, 1, 4, 12]⟩,.terminal⟩]
def t10824 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) .done .done))
def c10825 : Cut := ⟨10825,[(58951981266903670,61310060517579817),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f10825 : AnnotatedLeaf := [⟨⟨35616861840305237,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12890292853394787,[0, 9, 2, 10, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨23550439344227911,[0, 2, 10, 1, 4, 12]⟩,.terminal⟩]
def t10825 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) .done .done))
def c10846 : Cut := ⟨10846,[(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(205152894808824767,212227132560853208),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389)]⟩
def f10846 : AnnotatedLeaf := [⟨⟨8674673634382285,[11, 2, 12, 8, 1, 5, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21507405512565288,[11, 2, 9, 8, 3, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨41875514890980362,[0, 6, 7, 9, 8, 3, 5, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t10846 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done .done))
def c11078 : Cut := ⟨11078,[(16506554754733027,18864634005409174),(84890853024341283,113187804032455044),(7074237752028440,14148475504056880),(-21757574346970227,-10878787173485114),(8610882487532388,10763603109415485),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777),(-10878787173485114,0),(2152720621883097,4305441243766194)]⟩
def f11078 : AnnotatedLeaf := [⟨⟨39348157902552417,[2, 1, 11, 4, 12, 0]⟩,(.cut 1 4 true (.side 11 true) .terminal .terminal)⟩,⟨⟨15491782766626546,[4, 0, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨17217653368748972,[4, 12, 2, 10, 1]⟩,.terminal⟩]
def t11078 : CornerProof.Search := (.branch (2,1) (.branch (0,0) .done .done) .done)
def cuts : List Cut := [c10687,c10698,c10705,c10767,c10824,c10825,c10846,c11078]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10687,t10687,c10687.box),(f10698,t10698,c10698.box),(f10705,t10705,c10705.box),(f10767,t10767,c10767.box),(f10824,t10824,c10824.box),(f10825,t10825,c10825.box),(f10846,t10846,c10846.box),(f11078,t11078,c11078.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10687 : FifthStrict.CornerKernel.rawCheck f10687 t10687 c10687.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10687 : StrictCut c10687 := physical c10687 f10687 t10687 check10687
theorem check10698 : FifthStrict.CornerKernel.rawCheck f10698 t10698 c10698.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10698 : StrictCut c10698 := physical c10698 f10698 t10698 check10698
theorem check10705 : FifthStrict.CornerKernel.rawCheck f10705 t10705 c10705.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10705 : StrictCut c10705 := physical c10705 f10705 t10705 check10705
theorem check10767 : FifthStrict.CornerKernel.rawCheck f10767 t10767 c10767.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10767 : StrictCut c10767 := physical c10767 f10767 t10767 check10767
theorem check10824 : FifthStrict.CornerKernel.rawCheck f10824 t10824 c10824.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10824 : StrictCut c10824 := physical c10824 f10824 t10824 check10824
theorem check10825 : FifthStrict.CornerKernel.rawCheck f10825 t10825 c10825.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10825 : StrictCut c10825 := physical c10825 f10825 t10825 check10825
theorem check10846 : FifthStrict.CornerKernel.rawCheck f10846 t10846 c10846.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10846 : StrictCut c10846 := physical c10846 f10846 t10846 check10846
theorem check11078 : FifthStrict.CornerKernel.rawCheck f11078 t11078 c11078.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11078 : StrictCut c11078 := physical c11078 f11078 t11078 check11078
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10687
  · exact area10698
  · exact area10705
  · exact area10767
  · exact area10824
  · exact area10825
  · exact area10846
  · exact area11078
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0267
