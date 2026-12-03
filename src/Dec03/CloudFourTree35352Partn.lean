import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35352
def cn0 : Cut := ⟨35352,[(0,9432317002704587),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 4, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨35352,[(9432317002704587,18864634005409174),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨53359808838572544,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨18697785199355392,[0, 2, 1, 4]⟩,.terminal⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨35352,[(0,18864634005409174),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(0,5439393586742556),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 0 (9432317002704587) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 0 (9432317002704587) splitn arean0 arean1
end FifthStrict.CloudFourTree35352
