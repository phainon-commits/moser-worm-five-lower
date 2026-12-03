import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree18031
def cn0 : Cut := ⟨18031,[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-6986097592975694,-3493048796487847)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨27241501760613637,[0, 9, 8, 10, 1, 6, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨44816092277314298,[4, 7, 0, 2, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1 : Cut := ⟨18031,[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-3493048796487847,0)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨27241501760613637,[0, 9, 8, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨44816092277314298,[4, 7, 0, 2, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def tn1 : CornerProof.Search := .done
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨18031,[(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,-2719696793371279),(-6986097592975694,0)]⟩
theorem splitn : WormCoverage.split cn.box 8 (-3493048796487847) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 8 (-3493048796487847) splitn arean0 arean1
end FifthStrict.CloudFourTree18031
