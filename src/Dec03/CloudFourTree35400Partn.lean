import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35400
def cn0 : Cut := ⟨35400,[(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,7074237752028440),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(-2152720621883098,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨5953008876060237,[2, 3, 1, 5, 12, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨13712233652459100,[7, 3, 1, 4, 12, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨11597814740283705,[0, 2, 10, 1, 5, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22437220709244834,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18357316059880058,[0, 2, 8, 10, 1, 4]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (1,3) .done .done)))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨35400,[(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(7074237752028440,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(-2152720621883098,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨14580563689413150,[0, 9, 2, 3, 1, 5, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7790835722327361,[0, 9, 7, 3, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨17800242835598103,[0, 9, 2, 8, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨31885951790589319,[0, 9, 2, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨35400,[(14148475504056880,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(0,5439393586742556),(0,2152720621883097),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(-2152720621883098,0)]⟩
theorem splitn : WormCoverage.split cn.box 2 (7074237752028440) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (7074237752028440) splitn arean0 arean1
end FifthStrict.CloudFourTree35400
