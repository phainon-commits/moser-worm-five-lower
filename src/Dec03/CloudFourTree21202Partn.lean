import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree21202
def cn0 : Cut := ⟨21202,[(9432317002704587,14148475504056880),(113187804032455044,134410517288540364),(0,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-17678029156913310),(6458161865649291,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨5737493901984931,[2, 5, 10, 1, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5199715324023509,[4, 12, 2, 5, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16102249210836475,[2, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7654303867793753,[8, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨37363831733289265,[4, 12, 2, 10, 1, 11, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (1,3) .done .done) .done))
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn10 : Cut := ⟨21202,[(9432317002704587,14148475504056880),(113187804032455044,134410517288540364),(0,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-17678029156913310,-13598483966856393),(6458161865649291,9687242798473936),(-8159090380113836,-6799241983428197),(0,4305441243766194)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨5737493901984931,[2, 5, 10, 1, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5199715324023509,[4, 12, 2, 5, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16102249210836475,[2, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7654303867793753,[8, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨37363831733289265,[4, 12, 2, 10, 1, 11, 6]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def tn10 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (1,3) .done .done) .done))
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn110 : Cut := ⟨21202,[(9432317002704587,14148475504056880),(113187804032455044,123799160660497704),(0,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-17678029156913310,-13598483966856393),(9687242798473936,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]⟩
def fn110 : AnnotatedLeaf := [⟨⟨5737493901984931,[2, 5, 10, 1, 4, 7]⟩,(.cut 3 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨5199715324023509,[4, 12, 2, 5, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16102249210836475,[2, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7654303867793753,[8, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨37363831733289265,[4, 12, 2, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def tn110 : CornerProof.Search := .done
theorem checkn110 : CornerKernel.rawCheck fn110 tn110 cn110.box = true := by decide +kernel
theorem arean110 : StrictCut cn110 := physical cn110 fn110 tn110 checkn110
def cn111 : Cut := ⟨21202,[(9432317002704587,14148475504056880),(123799160660497704,134410517288540364),(0,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-17678029156913310,-13598483966856393),(9687242798473936,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]⟩
def fn111 : AnnotatedLeaf := [⟨⟨5737493901984931,[2, 5, 10, 1, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5199715324023509,[4, 12, 2, 5, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16102249210836475,[2, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7654303867793753,[8, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨37363831733289265,[4, 12, 2, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def tn111 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done .done))
theorem checkn111 : CornerKernel.rawCheck fn111 tn111 cn111.box = true := by decide +kernel
theorem arean111 : StrictCut cn111 := physical cn111 fn111 tn111 checkn111
def cn11 : Cut := ⟨21202,[(9432317002704587,14148475504056880),(113187804032455044,134410517288540364),(0,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-17678029156913310,-13598483966856393),(9687242798473936,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]⟩
theorem splitn11 : WormCoverage.split cn11.box 1 (123799160660497704) = some (cn110.box,cn111.box) := by decide +kernel
theorem arean11 : StrictCut cn11 :=
  CloudFourSplit.join cn11 cn110 cn111 1 (123799160660497704) splitn11 arean110 arean111
def cn1 : Cut := ⟨21202,[(9432317002704587,14148475504056880),(113187804032455044,134410517288540364),(0,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-17678029156913310,-13598483966856393),(6458161865649291,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]⟩
theorem splitn1 : WormCoverage.split cn1.box 6 (9687242798473936) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 6 (9687242798473936) splitn1 arean10 arean11
def cn : Cut := ⟨21202,[(9432317002704587,14148475504056880),(113187804032455044,134410517288540364),(0,7074237752028440),(-23117422743655867,-21757574346970227),(8610882487532388,10763603109415485),(-21757574346970227,-13598483966856393),(6458161865649291,12916323731298582),(-8159090380113836,-6799241983428197),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 5 (-17678029156913310) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 5 (-17678029156913310) splitn arean0 arean1
end FifthStrict.CloudFourTree21202
