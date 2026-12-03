import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21219
def cn0 : Cut := ⟨21219,[(68384298269608258,70742377520284405),(152096111668611465,155633230544625685),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-5755067818159553),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-8610882487532389,0)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨12580368826538093,[4, 9, 8, 5, 1, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨11868448905483072,[4, 8, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14830135616168439,[8, 2, 10, 1, 6, 4, 0, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32778640689738331,[4, 7, 8, 5, 1, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (2,1) .done .done)
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨21219,[(68384298269608258,70742377520284405),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-5755067818159553),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨12580368826538093,[4, 9, 8, 5, 1, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11868448905483072,[4, 8, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14830135616168439,[8, 2, 10, 1, 6, 4, 0, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32778640689738331,[4, 7, 8, 5, 1, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := (.branch (2,1) .done .done)
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨21219,[(68384298269608258,70742377520284405),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-5755067818159553),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 7, 8, 2, 1, 11]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨21219,[(68384298269608258,70742377520284405),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-5755067818159553),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-8610882487532389,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 8 (-4305441243766195) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 8 (-4305441243766195) splitn1 arean10 arean11
def cn : Cut := ⟨21219,[(68384298269608258,70742377520284405),(152096111668611465,155633230544625685),(0,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-5755067818159553),(-19037877553598949,-17678029156913310),(-13992684042240132,-12916323731298583),(-5439393586742557,0),(-8610882487532389,0)]⟩
theorem splitn : WormCoverage.split cn.box 2 (14148475504056880) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (14148475504056880) splitn arean0 arean1
end FifthStrict.CloudFourTree21219
