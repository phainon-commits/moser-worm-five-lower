import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree31484
def cn : Cut := ⟨31484,[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-13598483966856393,-8159090380113836),(-8610882487532389,0),(0,2719696793371278),(0,4305441243766194)]⟩
def fn : AnnotatedLeaf := [⟨⟨19412579551032658,[0, 2, 12, 1, 9, 8, 4]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15685083911833741,[0, 2, 7, 12, 1, 9, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20606083030169157,[0, 6, 2, 7, 12, 1, 9, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16353847544892378,[0, 6, 2, 12, 1, 5]⟩,(.rotate 5 .terminal)⟩]
def tn : CornerProof.Search := .done
theorem checkn : CornerKernel.rawCheck fn tn cn.box = true := by decide +kernel
theorem arean : StrictCut cn := physical cn fn tn checkn
end FifthStrict.CloudFourTree31484
