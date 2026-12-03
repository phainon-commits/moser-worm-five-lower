import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree37732
def cn0 : Cut := ⟨37732,[(61310060517579817,61899580330248853),(208579478719963542,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6861796982252374,-6727251943384680),(6969223033013899,7139204082599604),(-8879972565267777,-8745427526400083),(2379734694199868,2464725218992720),(-1883630544147711,-1749085505280018)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨30420813858911717,[0, 9, 2, 8, 1, 4, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27354852486785676,[0, 9, 7, 2, 1, 4, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7894766992952466,[0, 7, 2, 8, 1, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3686041252197776,[0, 9, 2, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2400975777515527,[0, 9, 7, 2, 8, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨300143669564774,[0, 7, 8, 10, 1, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨37732,[(61310060517579817,61899580330248853),(208579478719963542,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6861796982252374,-6727251943384680),(6969223033013899,7139204082599604),(-8879972565267777,-8812700045833930),(2464725218992720,2549715743785573),(-1883630544147711,-1749085505280018)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨15375362895307776,[12, 0, 9, 8, 10, 1, 11, 6]⟩,.terminal⟩,⟨⟨42645338782614016,[6, 12, 0, 9, 7, 8, 10, 1]⟩,.terminal⟩,⟨⟨14036892360006144,[12, 0, 9, 7, 8, 1, 11, 4]⟩,.terminal⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn11 : Cut := ⟨37732,[(61310060517579817,61899580330248853),(208579478719963542,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6861796982252374,-6727251943384680),(6969223033013899,7139204082599604),(-8812700045833930,-8745427526400083),(2464725218992720,2549715743785573),(-1883630544147711,-1749085505280018)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨21382474075078982,[0, 9, 2, 8, 10, 1, 4, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13056993899157364,[0, 7, 2, 8, 10, 1, 4, 6, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨12741705647610612,[0, 9, 7, 2, 8, 10, 1, 11, 4, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 11 true) .terminal .terminal))⟩,⟨⟨11324485112398826,[0, 9, 2, 8, 10, 1, 11, 4, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7997936974556734,[0, 9, 7, 2, 3, 4, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4658523416992346,[0, 9, 7, 2, 3, 1, 11, 4, 6, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨895474912133072,[0, 9, 7, 2, 8, 1, 11, 4, 6, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨37732,[(61310060517579817,61899580330248853),(208579478719963542,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6861796982252374,-6727251943384680),(6969223033013899,7139204082599604),(-8879972565267777,-8745427526400083),(2464725218992720,2549715743785573),(-1883630544147711,-1749085505280018)]⟩
theorem splitn1 : WormCoverage.split cn1.box 6 (-8812700045833930) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 6 (-8812700045833930) splitn1 arean10 arean11
def cn : Cut := ⟨37732,[(61310060517579817,61899580330248853),(208579478719963542,208690013684838987),(4863538454519552,5305678314021330),(16318180760227669,16488161809813373),(-6861796982252374,-6727251943384680),(6969223033013899,7139204082599604),(-8879972565267777,-8745427526400083),(2379734694199868,2549715743785573),(-1883630544147711,-1749085505280018)]⟩
theorem splitn : WormCoverage.split cn.box 7 (2464725218992720) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (2464725218992720) splitn arean0 arean1
end FifthStrict.CloudFourTree37732
