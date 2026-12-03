import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0788
def c24269 : Cut := ⟨24269,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-13598483966856393,-10878787173485114),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f24269 : AnnotatedLeaf := [⟨⟨10791408477630058,[4, 0, 9, 6, 2, 7, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2387757649770446,[2, 7, 10, 1, 3, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨29291239686710361,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5906152488788351,[4, 0, 6, 2, 7, 1, 3]⟩,(.rotate 1 .terminal)⟩,⟨⟨11233425756244585,[2, 7, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7395702789331207,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5051907189452924,[4, 0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t24269 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) (.branch (2,3) (.branch (1,3) .done .done) .done) .done))
theorem check24269 : FifthStrict.CornerKernel.rawCheck f24269 t24269 c24269.box = true := by decide +kernel
theorem area24269 : StrictCut c24269 := physical c24269 f24269 t24269 check24269
def c24581 : Cut := ⟨24581,[(71067360526655314,71190887830720333),(344604553604916212,344869090411386463),(3537118876014220,3597886077638097),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f24581 : AnnotatedLeaf := [⟨⟨10043840915445676,[6, 2, 7, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨1128214396763122,[0, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨4067564065809840,[0, 6, 2, 1, 3, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨945783808036696,[0, 6, 2, 7, 1, 3, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9928190999030593,[2, 7, 1, 3, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5345347473768766,[0, 6, 2, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨40598652379073240,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t24581 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done .done) (.branch (1,0) .done (.branch (2,0) .done .done)))
theorem check24581 : FifthStrict.CornerKernel.rawCheck f24581 t24581 c24581.box = true := by decide +kernel
theorem area24581 : StrictCut c24581 := physical c24581 f24581 t24581 check24581
def c24590 : Cut := ⟨24590,[(71067360526655314,71190887830720333),(344604553604916212,344869090411386463),(3886116453789807,7074237752028440),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f24590 : AnnotatedLeaf := [⟨⟨4907400944814225,[2, 7, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7140672517286906,[4, 0, 9, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18833877100558021,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨373308777432293,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10397189379041493,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨14500790960839176,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 3 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15904354357955819,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t24590 : CornerProof.Search := (.branch (2,3) (.branch (0,0) .done (.branch (0,1) (.branch (1,0) .done .done) .done)) .done)
theorem check24590 : FifthStrict.CornerKernel.rawCheck f24590 t24590 c24590.box = true := by decide +kernel
theorem area24590 : StrictCut c24590 := physical c24590 f24590 t24590 check24590
def c25509 : Cut := ⟨25509,[(71232063598742005,71355590902807024),(344604553604916212,344869090411386463),(3537118876014220,3597886077638097),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f25509 : AnnotatedLeaf := [⟨⟨10043840915445676,[6, 2, 7, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨1128214396763122,[0, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨4067564065809840,[0, 6, 2, 1, 3, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨945783808036696,[0, 6, 2, 7, 1, 3, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9928190999030593,[2, 7, 1, 3, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨5345347473768766,[0, 6, 2, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨40598652379073240,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t25509 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done .done) (.branch (1,0) .done (.branch (2,0) .done .done)))
theorem check25509 : FifthStrict.CornerKernel.rawCheck f25509 t25509 c25509.box = true := by decide +kernel
theorem area25509 : StrictCut c25509 := physical c25509 f25509 t25509 check25509
def c25517 : Cut := ⟨25517,[(71232063598742005,71355590902807024),(344604553604916212,344869090411386463),(3597886077638097,3886116453789807),(-13935491528299065,-13647261152147355),(-7534522176590841,-7334798065236749),(-14073110761309414,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f25517 : AnnotatedLeaf := [⟨⟨33935662190685120,[6, 2, 7, 1, 11, 8, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨142534172405069,[4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨10259907917011412,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨4065735820533909,[6, 2, 7, 10, 1, 11, 3, 4, 0]⟩,.terminal⟩,⟨⟨2222752172549460,[2, 7, 10, 1, 3, 8, 12, 0, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨13629513047713033,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7801488717029929,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t25517 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done (.branch (0,0) .done (.branch (1,3) .done .done))) .done)
theorem check25517 : FifthStrict.CornerKernel.rawCheck f25517 t25517 c25517.box = true := by decide +kernel
theorem area25517 : StrictCut c25517 := physical c25517 f25517 t25517 check25517
def c26630 : Cut := ⟨26630,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,-679924198342820),(-4305441243766195,-3229080932824647),(-6799241983428197,0),(-6458161865649292,-2152720621883098),(-679924198342820,0),(-1076360310941549,0)]⟩
def f26630 : AnnotatedLeaf := [⟨⟨8578666257813971,[0, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨7733527381040275,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨15142406694074852,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨651945189341013,[2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨11430641050058118,[0, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19261678640847963,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9258728824751742,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t26630 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (2,1) (.branch (0,0) .done .done) .done)) .done)
theorem check26630 : FifthStrict.CornerKernel.rawCheck f26630 t26630 c26630.box = true := by decide +kernel
theorem area26630 : StrictCut c26630 := physical c26630 f26630 t26630 check26630
def c26660 : Cut := ⟨26660,[(58951981266903670,61310060517579817),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,1076360310941548)]⟩
def f26660 : AnnotatedLeaf := [⟨⟨8114662261703433,[2, 7, 1, 11, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3921574155309899,[2, 7, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3465275205672243,[2, 7, 10, 1, 3, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7541990297694524,[2, 7, 10, 1, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21536063322117330,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18500961864788351,[2, 7, 10, 1, 11, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8977066930642151,[2, 10, 1, 8, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩]
def t26660 : CornerProof.Search := (.branch (1,3) .done (.branch (2,3) (.branch (0,1) (.branch (2,0) .done .done) .done) .done))
theorem check26660 : FifthStrict.CornerKernel.rawCheck f26660 t26660 c26660.box = true := by decide +kernel
theorem area26660 : StrictCut c26660 := physical c26660 f26660 t26660 check26660
def c26915 : Cut := ⟨26915,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-5381801554707744),(3399620991714097,4079545190056917),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f26915 : AnnotatedLeaf := [⟨⟨15100071257210429,[0, 9, 6, 2, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨8605278631896374,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11044325793800059,[0, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8662338158254188,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨7508772243737425,[0, 9, 2, 1, 8, 4, 5, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8820417891723732,[0, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨12316390061305725,[0, 9, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t26915 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (1,3) (.branch (0,3) .done .done) .done)) .done)
theorem check26915 : FifthStrict.CornerKernel.rawCheck f26915 t26915 c26915.box = true := by decide +kernel
theorem area26915 : StrictCut c26915 := physical c26915 f26915 t26915 check26915
def cuts : List Cut := [c24269,c24581,c24590,c25509,c25517,c26630,c26660,c26915]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area24269
  · exact area24581
  · exact area24590
  · exact area25509
  · exact area25517
  · exact area26630
  · exact area26660
  · exact area26915
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0788
