import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree14298
def cn0 : Cut := ⟨14298,[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-8610882487532389,-7534522176590841),(2039772595028458,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨5386059083037532,[0, 9, 8, 1, 3, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨2290127970820090,[0, 9, 7, 8, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨11950295498282413,[0, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨23904172547222469,[0, 9, 2, 10, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22022570638638107,[0, 9, 7, 8, 10, 1, 3, 4, 12]⟩,(.rotate 8 .terminal)⟩,⟨⟨6504368299927322,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (0,1) (.branch (1,0) .done (.branch (1,3) .done (.branch (0,0) .done .done))) .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨14298,[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-6458161865649292,-5381801554707744),(6119317785085375,6799241983428195),(-8610882487532389,-7534522176590841),(2039772595028458,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨5341306411837525,[0, 9, 7, 8, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨12498405106203724,[0, 2, 10, 1, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31672440383653732,[0, 9, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7565553563290491,[0, 9, 7, 8, 1, 3, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14979888572942461,[0, 9, 7, 8, 10, 1, 3, 6, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨14298,[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(14278408165199210,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(2039772595028458,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
theorem splitn : WormCoverage.split cn.box 5 (6119317785085375) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (6119317785085375) splitn arean0 arean1
end FifthStrict.CloudFourTree14298
