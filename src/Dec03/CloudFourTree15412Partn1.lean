import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree15412
def cn1 : Cut := ⟨15412,[(0,2358079250676146),(440371300063770407,442139859501777517),(0,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,12615187119478738),(-18357953355256130,-17678029156913310),(13992684042240130,15069044353181679),(-5439393586742557,0),(4305441243766194,8610882487532388)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨26012641882139404,[8, 2, 6, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨29526599850375976,[8, 2, 10, 1, 7, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14481230653188435,[2, 1, 11, 4, 8, 12]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨2037121652224120,[9, 10, 1, 4, 8]⟩,.terminal⟩]
def tn1 : CornerProof.Search := (.branch (2,0) .done .done)
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
end FifthStrict.CloudFourTree15412
