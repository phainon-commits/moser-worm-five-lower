import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22213
def cn0 : Cut := ⟨22213,[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-6996342021120067,-6458161865649292),(5439393586742556,6119317785085375),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨6247326893929055,[0, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨10030810020139857,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13751320429653845,[0, 9, 7, 8, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨12420446643732436,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨16820091734545769,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12787598315926971,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (0,1) .done .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨22213,[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-6996342021120067,-6458161865649292),(6119317785085375,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨10031025616461218,[0, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨2752286713772376,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11366671920950948,[0, 9, 7, 8, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20966993373119189,[0, 9, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨20374062993007269,[0, 9, 7, 8, 10, 1, 3, 6, 4, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨787715459508930,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5778837961108003,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (0,0) .done (.branch (1,3) .done (.branch (0,3) .done .done)))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨22213,[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
theorem splitn : WormCoverage.split cn.box 5 (6119317785085375) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (6119317785085375) splitn arean0 arean1
end FifthStrict.CloudFourTree22213
