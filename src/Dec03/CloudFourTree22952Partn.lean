import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22952
def cn000 : Cut := ⟨22952,[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn000 : AnnotatedLeaf := [⟨⟨25784463560658464,[0, 2, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16171654090391586,[0, 2, 5, 10, 1, 11, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14338836789017270,[0, 9, 2, 5, 10, 1, 3, 7]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9220719003043750,[0, 9, 5, 2, 10, 1, 3, 7]⟩,(.cut 1 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨6142470755114508,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨399449839702358,[0, 2, 10, 1, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def tn000 : CornerProof.Search := .done
theorem checkn000 : CornerKernel.rawCheck fn000 tn000 cn000.box = true := by decide +kernel
theorem arean000 : StrictCut cn000 := physical cn000 fn000 tn000 checkn000
def cn001 : Cut := ⟨22952,[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn001 : AnnotatedLeaf := [⟨⟨33489307647629426,[0, 9, 2, 5, 10, 1, 3, 7, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨23199556101454848,[0, 2, 5, 10, 1, 11, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6227982750398070,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5803740486202273,[0, 9, 2, 5, 1, 7, 4, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨3337007052243319,[0, 2, 5, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def tn001 : CornerProof.Search := .done
theorem checkn001 : CornerKernel.rawCheck fn001 tn001 cn001.box = true := by decide +kernel
theorem arean001 : StrictCut cn001 := physical cn001 fn001 tn001 checkn001
def cn00 : Cut := ⟨22952,[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn00 : WormCoverage.split cn00.box 5 (2719696793371278) = some (cn000.box,cn001.box) := by decide +kernel
theorem arean00 : StrictCut cn00 :=
  CloudFourSplit.join cn00 cn000 cn001 5 (2719696793371278) splitn00 arean000 arean001
def cn010 : Cut := ⟨22952,[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn010 : AnnotatedLeaf := [⟨⟨20206609454317031,[0, 2, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13982300461497666,[0, 9, 2, 5, 10, 1, 3, 7]⟩,(.cut 4 7 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12147280352642412,[0, 2, 10, 3, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨11976653280730416,[0, 9, 2, 1, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10483938434377328,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3244735454464234,[0, 5, 2, 10, 1, 11, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨16076599898849,[0, 9, 5, 2, 10, 1, 3, 7]⟩,(.cut 4 7 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩]
def tn010 : CornerProof.Search := .done
theorem checkn010 : CornerKernel.rawCheck fn010 tn010 cn010.box = true := by decide +kernel
theorem arean010 : StrictCut cn010 := physical cn010 fn010 tn010 checkn010
def cn011 : Cut := ⟨22952,[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn011 : AnnotatedLeaf := [⟨⟨22809585375944911,[0, 9, 2, 5, 10, 1, 3, 7, 12]⟩,(.cut 4 8 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17522742097558476,[0, 9, 2, 1, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12758572343090168,[0, 2, 10, 3, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨10474688734712434,[0, 2, 5, 10, 1, 11, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8492005486621947,[0, 2, 10, 3, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def tn011 : CornerProof.Search := .done
theorem checkn011 : CornerKernel.rawCheck fn011 tn011 cn011.box = true := by decide +kernel
theorem arean011 : StrictCut cn011 := physical cn011 fn011 tn011 checkn011
def cn01 : Cut := ⟨22952,[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn01 : WormCoverage.split cn01.box 5 (2719696793371278) = some (cn010.box,cn011.box) := by decide +kernel
theorem arean01 : StrictCut cn01 :=
  CloudFourSplit.join cn01 cn010 cn011 5 (2719696793371278) splitn01 arean010 arean011
def cn0 : Cut := ⟨22952,[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,7074237752028440),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 3 (13598483966856391) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 3 (13598483966856391) splitn0 arean00 arean01
def cn100 : Cut := ⟨22952,[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn100 : AnnotatedLeaf := [⟨⟨20796077370050928,[0, 5, 1, 11, 7]⟩,.terminal⟩,⟨⟨17281617900700878,[0, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12551426967285638,[0, 9, 5, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9221119092976042,[0, 9, 2, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8719501307862078,[0, 9, 5, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3487851399052372,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def tn100 : CornerProof.Search := .done
theorem checkn100 : CornerKernel.rawCheck fn100 tn100 cn100.box = true := by decide +kernel
theorem arean100 : StrictCut cn100 := physical cn100 fn100 tn100 checkn100
def cn101 : Cut := ⟨22952,[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn101 : AnnotatedLeaf := [⟨⟨23097648862142920,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21551384265985468,[0, 9, 2, 5, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15170796262147108,[0, 2, 5, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12237764647652440,[0, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def tn101 : CornerProof.Search := .done
theorem checkn101 : CornerKernel.rawCheck fn101 tn101 cn101.box = true := by decide +kernel
theorem arean101 : StrictCut cn101 := physical cn101 fn101 tn101 checkn101
def cn10 : Cut := ⟨22952,[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn10 : WormCoverage.split cn10.box 5 (2719696793371278) = some (cn100.box,cn101.box) := by decide +kernel
theorem arean10 : StrictCut cn10 :=
  CloudFourSplit.join cn10 cn100 cn101 5 (2719696793371278) splitn10 arean100 arean101
def cn110 : Cut := ⟨22952,[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,2719696793371278),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn110 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def tn110 : CornerProof.Search := (.branch (0,1) .done (.branch (2,3) (.branch (2,0) .done (.branch (2,1) .done .done)) .done))
theorem checkn110 : CornerKernel.rawCheck fn110 tn110 cn110.box = true := by decide +kernel
theorem arean110 : StrictCut cn110 := physical cn110 fn110 tn110 checkn110
def cn111 : Cut := ⟨22952,[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn111 : AnnotatedLeaf := [⟨⟨32893999016445800,[0, 9, 2, 1, 3, 11, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14349242755290220,[0, 2, 5, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7258207656906166,[0, 9, 2, 1, 3, 11, 4]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6506878583439691,[0, 2, 1, 3, 11, 7]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4686755834473766,[0, 5, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3432645650792388,[0, 9, 2, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2929864540579905,[0, 9, 5, 1, 3, 11, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def tn111 : CornerProof.Search := .done
theorem checkn111 : CornerKernel.rawCheck fn111 tn111 cn111.box = true := by decide +kernel
theorem arean111 : StrictCut cn111 := physical cn111 fn111 tn111 checkn111
def cn11 : Cut := ⟨22952,[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn11 : WormCoverage.split cn11.box 5 (2719696793371278) = some (cn110.box,cn111.box) := by decide +kernel
theorem arean11 : StrictCut cn11 :=
  CloudFourSplit.join cn11 cn110 cn111 5 (2719696793371278) splitn11 arean110 arean111
def cn1 : Cut := ⟨22952,[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 3 (13598483966856391) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 3 (13598483966856391) splitn1 arean10 arean11
def cn : Cut := ⟨22952,[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-6458161865649292,-5919981710178518),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 2 (7074237752028440) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 2 (7074237752028440) splitn arean0 arean1
end FifthStrict.CloudFourTree22952
