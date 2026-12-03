import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree17167
def cn0 : Cut := ⟨17167,[(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨15065005813266229,[2, 10, 1, 4, 7, 9]⟩,(.cut 2 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨6649487459956540,[2, 10, 1, 4, 7, 0]⟩,(.cut 2 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨8487643897658794,[2, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9545432012255413,[4, 9, 2, 5, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6767828727508940,[2, 1, 4, 7, 9]⟩,.terminal⟩,⟨⟨25542196127282016,[4, 0, 2, 1, 11]⟩,.terminal⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨17167,[(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨12148619950417860,[2, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13662663888553397,[4, 9, 2, 5, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨9686996779248181,[2, 1, 4, 7, 9]⟩,.terminal⟩,⟨⟨36559313419708496,[4, 0, 2, 1, 11]⟩,.terminal⟩]
def tn1 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done .done) .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨17167,[(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-1614540466412324,-1076360310941549),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 2 (7074237752028440) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (7074237752028440) splitn arean0 arean1
end FifthStrict.CloudFourTree17167
