import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree35389
def cn0 : Cut := ⟨35389,[(14148475504056880,16506554754733027),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def fn0 : AnnotatedLeaf := [⟨⟨7455262285312512,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11660057783487744,[0, 8, 3, 1, 6, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10036625238639104,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5650680458976512,[0, 8, 3, 1, 4]⟩,.terminal⟩,⟨⟨8962213815325952,[0, 8, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16560145844463616,[1, 4, 12, 0, 9, 2]⟩,(.cut 0 2 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11732608611722496,[1, 6, 7, 12, 0, 9, 8]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩]
def tn0 : CornerProof.Search := .done
theorem checkn0 : CornerKernel.rawCheck fn0 tn0 cn0.box = true := by decide +kernel
theorem arean0 : StrictCut cn0 := physical cn0 fn0 tn0 checkn0
def cn1000 : Cut := ⟨35389,[(14148475504056880,16506554754733027),(155633230544625685,159170349420639905),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]⟩
def fn1000 : AnnotatedLeaf := [⟨⟨7455262285312512,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11660057783487744,[0, 8, 3, 1, 6, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10036625238639104,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5650680458976512,[0, 8, 3, 1, 4]⟩,.terminal⟩,⟨⟨8962213815325952,[0, 8, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16560145844463616,[1, 4, 12, 0, 9, 2]⟩,(.cut 0 2 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11732608611722496,[1, 6, 7, 12, 0, 9, 8]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩]
def tn1000 : CornerProof.Search := .done
theorem checkn1000 : CornerKernel.rawCheck fn1000 tn1000 cn1000.box = true := by decide +kernel
theorem arean1000 : StrictCut cn1000 := physical cn1000 fn1000 tn1000 checkn1000
def cn1001 : Cut := ⟨35389,[(14148475504056880,16506554754733027),(155633230544625685,159170349420639905),(10611356628042660,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]⟩
def fn1001 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩]
def tn1001 : CornerProof.Search := .done
theorem checkn1001 : CornerKernel.rawCheck fn1001 tn1001 cn1001.box = true := by decide +kernel
theorem arean1001 : StrictCut cn1001 := physical cn1001 fn1001 tn1001 checkn1001
def cn100 : Cut := ⟨35389,[(14148475504056880,16506554754733027),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]⟩
theorem splitn100 : WormCoverage.split cn100.box 2 (10611356628042660) = some (cn1000.box,cn1001.box) := by decide +kernel
theorem arean100 : StrictCut cn100 :=
  CloudFourSplit.join cn100 cn1000 cn1001 2 (10611356628042660) splitn100 arean1000 arean1001
def cn101 : Cut := ⟨35389,[(14148475504056880,16506554754733027),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def fn101 : AnnotatedLeaf := [⟨⟨7455262285312512,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11660057783487744,[0, 8, 3, 1, 6, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10036625238639104,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5650680458976512,[0, 8, 3, 1, 4]⟩,.terminal⟩,⟨⟨8962213815325952,[0, 8, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16560145844463616,[1, 4, 12, 0, 9, 2]⟩,(.cut 0 2 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11732608611722496,[1, 6, 7, 12, 0, 9, 8]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩]
def tn101 : CornerProof.Search := (.branch (2,0) .done (.branch (1,3) (.branch (2,3) .done (.branch (0,1) .done (.branch (1,1) .done (.branch (1,0) (.branch (0,0) .done (.branch (2,2) (.branch (0,3) .done .done) .done)) .done)))) .done))
theorem checkn101 : CornerKernel.rawCheck fn101 tn101 cn101.box = true := by decide +kernel
theorem arean101 : StrictCut cn101 := physical cn101 fn101 tn101 checkn101
def cn10 : Cut := ⟨35389,[(14148475504056880,16506554754733027),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(0,2719696793371278),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
theorem splitn10 : WormCoverage.split cn10.box 8 (2152720621883097) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 8 (2152720621883097) splitn10 arean100 arean101
def cn11 : Cut := ⟨35389,[(14148475504056880,16506554754733027),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def fn11 : AnnotatedLeaf := [⟨⟨7455262285312512,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11660057783487744,[0, 8, 3, 1, 6, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨10036625238639104,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5650680458976512,[0, 8, 3, 1, 4]⟩,.terminal⟩,⟨⟨8962213815325952,[0, 8, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16560145844463616,[1, 4, 12, 0, 9, 2]⟩,(.cut 0 2 true (.side 4 true) .terminal .terminal)⟩,⟨⟨11732608611722496,[1, 6, 7, 12, 0, 9, 8]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩]
def tn11 : CornerProof.Search := .done
theorem checkn11 : CornerKernel.rawCheck fn11 tn11 cn11.box = true := by decide +kernel
theorem arean11 : StrictCut cn11 := physical cn11 fn11 tn11 checkn11
def cn1 : Cut := ⟨35389,[(14148475504056880,16506554754733027),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(0,5439393586742556),(7534522176590839,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
theorem splitn1 : WormCoverage.split cn1.box 5 (2719696793371278) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 5 (2719696793371278) splitn1 arean10 arean11
def cn : Cut := ⟨35389,[(14148475504056880,16506554754733027),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
theorem splitn : WormCoverage.split cn.box 7 (-2719696793371279) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 7 (-2719696793371279) splitn arean0 arean1
end FifthStrict.CloudFourTree35389
