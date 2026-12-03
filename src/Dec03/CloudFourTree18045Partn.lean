import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree18045
def cn0 : Cut := ⟨18045,[(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨40731712130783826,[0, 2, 8, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11354138511274367,[2, 8, 10, 1, 6, 4, 12, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19971743395869741,[2, 10, 1, 6, 4, 7, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨18045,[(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨11418031870750976,[0, 2, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨60639562167176960,[0, 2, 8, 1, 6, 4]⟩,.terminal⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨18045,[(16506554754733027,18864634005409174),(141484755040568805,155633230544625685),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 2 (7074237752028440) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (7074237752028440) splitn arean0 arean1
end FifthStrict.CloudFourTree18045
