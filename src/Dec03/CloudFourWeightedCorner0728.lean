import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0728
def c33984 : Cut := ⟨33984,[(67205258644270184,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(5439393586742556,5779355685913965),(-4305441243766195,-2152720621883098)]⟩
def f33984 : AnnotatedLeaf := [⟨⟨628116751798986,[0, 6, 2, 7, 10, 11, 1, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12447576472002904,[0, 6, 2, 7, 10, 11, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19418368167313813,[0, 6, 2, 7, 10, 11, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨39563532646812230,[0, 6, 2, 7, 10, 11, 1, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t33984 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (1,1) .done (.branch (0,1) .done .done))))
def c34139 : Cut := ⟨34139,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-24477271140341506,-21757574346970227),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f34139 : AnnotatedLeaf := [⟨⟨10845508011351534,[4, 2, 7, 12, 1, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7033647383441358,[2, 7, 1, 3, 4, 0, 6]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨15408469184530672,[4, 11, 2, 7, 12, 1, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38769969458604370,[2, 7, 12, 1, 8, 4, 6]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩]
def t34139 : CornerProof.Search := (.branch (0,0) .done (.branch (2,1) .done (.branch (2,3) .done (.branch (2,0) .done .done))))
def c34262 : Cut := ⟨34262,[(56593902016227524,58951981266903670),(205152894808824767,212227132560853208),(0,7074237752028440),(-2719696793371279,0),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f34262 : AnnotatedLeaf := [⟨⟨11354648895212937,[9, 2, 10, 1, 5, 6, 12]⟩,.terminal⟩,⟨⟨4498420487799019,[0, 7, 8, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29869010229900612,[9, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨26335514425015366,[0, 7, 8, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t34262 : CornerProof.Search := (.branch (2,0) .done (.branch (2,3) .done (.branch (1,0) .done (.branch (1,1) .done .done))))
def c34649 : Cut := ⟨34649,[(57772941641565597,58951981266903670),(304192223337222931,311266461089251372),(0,7074237752028440),(8159090380113834,9518938776799473),(-4305441243766195,-3767261088295421),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f34649 : AnnotatedLeaf := [⟨⟨12007193891966722,[0, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25269041857127701,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2457091610868928,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32324266677964582,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t34649 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done (.branch (0,0) (.branch (1,3) .done .done) .done)))
def c34796 : Cut := ⟨34796,[(73100456770960552,75458536021636699),(226375608064910089,228144167502917199),(7074237752028440,14148475504056880),(19037877553598947,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,13598483966856391),(-12916323731298583,-8610882487532389),(5439393586742556,5779355685913965),(-4305441243766195,0)]⟩
def f34796 : AnnotatedLeaf := [⟨⟨10939666545017531,[0, 9, 7, 8, 10, 3, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨36352584070778507,[0, 7, 2, 10, 3, 5, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1774230759324288,[0, 9, 2, 10, 1, 11, 5, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22991112662807608,[0, 9, 7, 8, 1, 11, 6]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def t34796 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (0,3) (.branch (1,3) .done .done) .done) .done))
def c34836 : Cut := ⟨34836,[(56593902016227524,66026219018932111),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(16318180760227669,17678029156913308),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f34836 : AnnotatedLeaf := [⟨⟨3666832401872126,[0, 2, 7, 1, 8, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17956031353908104,[0, 6, 2, 1, 8, 5, 10]⟩,(.rotate 3 .terminal)⟩,⟨⟨23944164199778970,[0, 6, 2, 7, 12, 3, 4, 5, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨26490566082368734,[0, 2, 7, 3, 4, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t34836 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (0,3) .done (.branch (1,1) .done .done))) .done)
def c2450 : Cut := ⟨2450,[(61310060517579817,63668139768255964),(84890853024341283,91965090776369723),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f2450 : AnnotatedLeaf := [⟨⟨23343230935814779,[0, 9, 8, 5, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨7731777454637286,[0, 9, 5, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨11801668976664660,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23816363763925660,[0, 9, 2, 10, 1, 11, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨5364552906885548,[0, 9, 8, 5, 1, 11, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t2450 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done (.branch (0,3) .done (.branch (1,0) .done .done))) .done)
def c2527 : Cut := ⟨2527,[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(14278408165199210,14958332363542030),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f2527 : AnnotatedLeaf := [⟨⟨23121228524635004,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨19939129860516929,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14164206350372519,[0, 9, 8, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4794208053034855,[0, 9, 8, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10038821249368627,[0, 9, 8, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t2527 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done)
def cuts : List Cut := [c33984,c34139,c34262,c34649,c34796,c34836,c2450,c2527]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33984,t33984,c33984.box),(f34139,t34139,c34139.box),(f34262,t34262,c34262.box),(f34649,t34649,c34649.box),(f34796,t34796,c34796.box),(f34836,t34836,c34836.box),(f2450,t2450,c2450.box),(f2527,t2527,c2527.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33984 : FifthStrict.CornerKernel.rawCheck f33984 t33984 c33984.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33984 : StrictCut c33984 := physical c33984 f33984 t33984 check33984
theorem check34139 : FifthStrict.CornerKernel.rawCheck f34139 t34139 c34139.box = true := check_of_batch batchCheckOK 1 rfl
theorem area34139 : StrictCut c34139 := physical c34139 f34139 t34139 check34139
theorem check34262 : FifthStrict.CornerKernel.rawCheck f34262 t34262 c34262.box = true := check_of_batch batchCheckOK 2 rfl
theorem area34262 : StrictCut c34262 := physical c34262 f34262 t34262 check34262
theorem check34649 : FifthStrict.CornerKernel.rawCheck f34649 t34649 c34649.box = true := check_of_batch batchCheckOK 3 rfl
theorem area34649 : StrictCut c34649 := physical c34649 f34649 t34649 check34649
theorem check34796 : FifthStrict.CornerKernel.rawCheck f34796 t34796 c34796.box = true := check_of_batch batchCheckOK 4 rfl
theorem area34796 : StrictCut c34796 := physical c34796 f34796 t34796 check34796
theorem check34836 : FifthStrict.CornerKernel.rawCheck f34836 t34836 c34836.box = true := check_of_batch batchCheckOK 5 rfl
theorem area34836 : StrictCut c34836 := physical c34836 f34836 t34836 check34836
theorem check2450 : FifthStrict.CornerKernel.rawCheck f2450 t2450 c2450.box = true := check_of_batch batchCheckOK 6 rfl
theorem area2450 : StrictCut c2450 := physical c2450 f2450 t2450 check2450
theorem check2527 : FifthStrict.CornerKernel.rawCheck f2527 t2527 c2527.box = true := check_of_batch batchCheckOK 7 rfl
theorem area2527 : StrictCut c2527 := physical c2527 f2527 t2527 check2527
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33984
  · exact area34139
  · exact area34262
  · exact area34649
  · exact area34796
  · exact area34836
  · exact area2450
  · exact area2527
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0728
