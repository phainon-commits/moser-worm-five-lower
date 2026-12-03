import Dec03.CloudFourSplit
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourTree22973
def cn00 : Cut := ⟨22973,[(56593902016227524,66026219018932111),(81353734148327062,82238013867330617),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn00 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩]
def tn00 : CornerProof.Search := .done
theorem checkn00 : CornerKernel.rawCheck fn00 tn00 cn00.box = true := by decide +kernel
theorem arean00 : StrictCut cn00 := physical cn00 fn00 tn00 checkn00
def cn010 : Cut := ⟨22973,[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn010 : AnnotatedLeaf := [⟨⟨35385116130151440,[0, 8, 5, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15004476108943774,[0, 8, 5, 2, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨14271125192345712,[0, 8, 2, 5, 10, 1, 7, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4322404849965450,[0, 8, 5, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3074471756521560,[0, 8, 5, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def tn010 : CornerProof.Search := (.branch (2,0) .done .done)
theorem checkn010 : CornerKernel.rawCheck fn010 tn010 cn010.box = true := by decide +kernel
theorem arean010 : StrictCut cn010 := physical cn010 fn010 tn010 checkn010
def cn011 : Cut := ⟨22973,[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn011 : AnnotatedLeaf := [⟨⟨28306785132607859,[0, 8, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨19000509149820788,[0, 5, 10, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7809103019751344,[0, 8, 5, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7127377365873620,[0, 2, 5, 10, 1, 3, 7, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6048328728279879,[0, 2, 5, 10, 1, 3, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3765490641594446,[0, 8, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩]
def tn011 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
theorem checkn011 : CornerKernel.rawCheck fn011 tn011 cn011.box = true := by decide +kernel
theorem arean011 : StrictCut cn011 := physical cn011 fn011 tn011 checkn011
def cn01 : Cut := ⟨22973,[(56593902016227524,66026219018932111),(82238013867330617,83122293586334172),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn01 : WormCoverage.split cn01.box 6 (-5381801554707744) = some (cn010.box,cn011.box) := by decide +kernel
theorem arean01 : StrictCut cn01 :=
  CloudFourSplit.join cn01 cn010 cn011 6 (-5381801554707744) splitn01 arean010 arean011
def cn0 : Cut := ⟨22973,[(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn0 : WormCoverage.split cn0.box 1 (82238013867330617) = some (cn00.box,cn01.box) := by decide +kernel
theorem arean0 : StrictCut cn0 :=
  CloudFourSplit.join cn0 cn00 cn01 1 (82238013867330617) splitn0 arean00 arean01
def cn10 : Cut := ⟨22973,[(66026219018932111,75458536021636699),(81353734148327062,82238013867330617),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn10 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 5, 1, 7]⟩,.terminal⟩]
def tn10 : CornerProof.Search := .done
theorem checkn10 : CornerKernel.rawCheck fn10 tn10 cn10.box = true := by decide +kernel
theorem arean10 : StrictCut cn10 := physical cn10 fn10 tn10 checkn10
def cn110 : Cut := ⟨22973,[(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-5381801554707744),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn110 : AnnotatedLeaf := [⟨⟨24410209559991314,[0, 9, 2, 10, 1, 11, 3, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22745867698119664,[0, 8, 2, 5, 10, 1, 3, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨20308760920579812,[0, 8, 5, 1, 11, 3, 7, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨4592755859237146,[0, 8, 2, 10, 1, 11, 3, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn110 : CornerProof.Search := (.branch (2,1) .done .done)
theorem checkn110 : CornerKernel.rawCheck fn110 tn110 cn110.box = true := by decide +kernel
theorem arean110 : StrictCut cn110 := physical cn110 fn110 tn110 checkn110
def cn111 : Cut := ⟨22973,[(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def fn111 : AnnotatedLeaf := [⟨⟨29126178605929659,[0, 8, 2, 1, 11, 3, 7, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩,⟨⟨23294471298057236,[0, 2, 5, 10, 1, 3, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17658733077862426,[0, 8, 2, 1, 11, 3, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1978211056078615,[0, 8, 2, 10, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def tn111 : CornerProof.Search := .done
theorem checkn111 : CornerKernel.rawCheck fn111 tn111 cn111.box = true := by decide +kernel
theorem arean111 : StrictCut cn111 := physical cn111 fn111 tn111 checkn111
def cn11 : Cut := ⟨22973,[(66026219018932111,75458536021636699),(82238013867330617,83122293586334172),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn11 : WormCoverage.split cn11.box 6 (-5381801554707744) = some (cn110.box,cn111.box) := by decide +kernel
theorem arean11 : StrictCut cn11 :=
  CloudFourSplit.join cn11 cn110 cn111 6 (-5381801554707744) splitn11 arean110 arean111
def cn1 : Cut := ⟨22973,[(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn1 : WormCoverage.split cn1.box 1 (82238013867330617) = some (cn10.box,cn11.box) := by decide +kernel
theorem arean1 : StrictCut cn1 :=
  CloudFourSplit.join cn1 cn10 cn11 1 (82238013867330617) splitn1 arean10 arean11
def cn : Cut := ⟨22973,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
theorem splitn : WormCoverage.split cn.box 0 (66026219018932111) = some (cn0.box,cn1.box) := by decide +kernel
theorem arean : StrictCut cn :=
  CloudFourSplit.join cn cn0 cn1 0 (66026219018932111) splitn arean0 arean1
end FifthStrict.CloudFourTree22973
