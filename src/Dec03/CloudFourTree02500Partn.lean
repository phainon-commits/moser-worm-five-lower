import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree02500
def cn00 : Cut := ⟨2500,[(9432317002704587,14148475504056880),(120262041784483484,141484755040568805),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-1359848396685640,0),(0,2152720621883097)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨4804784162295160,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨3965311965934729,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12106347243139485,[0, 9, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 1 6 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19741460387490505,[0, 9, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3715411113472117,[0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18068050450342854,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨9656228715253083,[0, 2, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def tn00 : CornerProof.Search := (.branch (1,3) (.branch (2,0) (.branch (1,2) (.branch (1,0) .done .done) .done) .done) (.branch (2,0) .done .done))
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn01 : Cut := ⟨2500,[(9432317002704587,14148475504056880),(120262041784483484,141484755040568805),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]⟩
def fn01 : AnnotatedLeaf := [⟨⟨4804784162295160,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨3965311965934729,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12106347243139485,[0, 9, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 0 6 true (.side 9 true) (.cut 3 6 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨19741460387490505,[0, 9, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3715411113472117,[0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18068050450342854,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨9656228715253083,[0, 2, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn01 : CornerProof.Search := (.branch (1,3) (.branch (2,0) (.branch (1,2) (.branch (1,0) .done .done) .done) .done) (.branch (2,0) (.branch (0,3) .done .done) .done))
theorem checkn01 : CornerKernel.rawCheck fn01 tn01 cn01.box = true := by decide +kernel
theorem arean01 : StrictCut cn01 := physical cn01 fn01 tn01 checkn01
def cn0 : Cut := ⟨2500,[(9432317002704587,14148475504056880),(120262041784483484,141484755040568805),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]⟩
theorem splitn0 : WormCoverage.split cn0.box 6 (4305441243766194) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 6 (4305441243766194) splitn0 arean00 arean01
def cn1 : Cut := ⟨2500,[(9432317002704587,14148475504056880),(120262041784483484,141484755040568805),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-5439393586742557,0),(0,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]⟩
def fn1 : AnnotatedLeaf := [⟨⟨4804784162295160,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3965311965934729,[0, 2, 10, 1, 11, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12106347243139485,[0, 9, 8, 3, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 3 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19741460387490505,[0, 9, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨3715411113472117,[0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18068050450342854,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨9656228715253083,[0, 2, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def tn1 : CornerProof.Search := (.branch (1,3) (.branch (2,0) (.branch (1,2) (.branch (0,1) .done .done) .done) .done) (.branch (0,3) .done .done))
theorem checkn1 : CornerKernel.rawCheck fn1 tn1 cn1.box = true := by decide +kernel
theorem arean1 : StrictCut cn1 := physical cn1 fn1 tn1 checkn1
def cn : Cut := ⟨2500,[(9432317002704587,14148475504056880),(120262041784483484,141484755040568805),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(0,4305441243766194),(-10878787173485114,0),(0,8610882487532388),(-1359848396685640,0),(0,2152720621883097)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-5439393586742557) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-5439393586742557) splitn arean0 arean1
end FifthStrict.CloudFourTree02500
