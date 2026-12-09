import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0103
def c26696 : Cut := ⟨26696,[(0,4716158501352293),(313035020527258482,314803579965265592),(0,7074237752028440),(-19037877553598949,-16318180760227671),(7534522176590839,8610882487532388),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]⟩
def f26696 : AnnotatedLeaf := [⟨⟨61835330077664256,[1, 5, 0, 2, 7, 10]⟩,.terminal⟩,⟨⟨10222263960263680,[1, 4, 0, 2, 7, 10]⟩,.terminal⟩]
def t26696 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (0,3) .done .done)))
def c28491 : Cut := ⟨28491,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-14278408165199213,-13598483966856393),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]⟩
def f28491 : AnnotatedLeaf := [⟨⟨21239379133825024,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨50818214904102912,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩]
def t28491 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c28603 : Cut := ⟨28603,[(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-5919981710178518,-5381801554707744),(-9518938776799475,-8159090380113836),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f28603 : AnnotatedLeaf := [⟨⟨14274047439266816,[6, 2, 1, 3, 5, 4, 0]⟩,.terminal⟩,⟨⟨57783546598661120,[6, 2, 7, 1, 3, 8, 5, 4, 0]⟩,.terminal⟩]
def t28603 : CornerProof.Search := (.branch (0,3) (.branch (0,1) (.branch (1,3) .done .done) .done) .done)
def c28702 : Cut := ⟨28702,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]⟩
def f28702 : AnnotatedLeaf := [⟨⟨36569368565745920,[7, 1, 11, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨35488225472182016,[7, 1, 3, 12, 0, 6, 2]⟩,.terminal⟩]
def t28702 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (0,1) .done .done)) .done)
def c32475 : Cut := ⟨32475,[(0,4716158501352293),(116724922908469264,120262041784483484),(0,10611356628042660),(-2719696793371279,0),(7534522176590839,8610882487532388),(1359848396685639,2719696793371278),(8610882487532388,9687242798473936),(0,2719696793371278),(0,2152720621883097)]⟩
def f32475 : AnnotatedLeaf := [⟨⟨27121990434835200,[1, 6, 4, 7, 0, 2, 5]⟩,.terminal⟩,⟨⟨44935603603092736,[4, 0, 9, 2, 5, 10, 1, 6]⟩,.terminal⟩]
def t32475 : CornerProof.Search := (.branch (0,3) (.branch (2,1) .done (.branch (0,0) .done .done)) .done)
def c33331 : Cut := ⟨33331,[(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(215764251436867428,219301370312881648),(-13598483966856393,-10878787173485114),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(4305441243766194,5381801554707742)]⟩
def f33331 : AnnotatedLeaf := [⟨⟨45555186207472896,[10, 11, 0, 2, 12, 1]⟩,.terminal⟩,⟨⟨26502407830455040,[0, 2, 1, 4, 11]⟩,.terminal⟩]
def t33331 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) .done (.branch (2,1) .done .done)))
def c243 : Cut := ⟨243,[(60131020892241743,61310060517579817),(28296951008113761,31834069884127981),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8998418316331530),(-19037877553598949,-16318180760227671),(-14544900296453554,-12916323731298583),(-2719696793371279,-2039772595028460),(-2152720621883098,0)]⟩
def f243 : AnnotatedLeaf := [⟨⟨6153159396092928,[0, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨54413925123583232,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨11490509518251776,[0, 2, 10, 1, 4]⟩,.terminal⟩]
def t243 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (0,3) .done .done)) .done)
def c282 : Cut := ⟨282,[(74279496396298625,75458536021636699),(35371188760142201,36255468479145756),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-8610882487532389,-8072702332061615),(-18725058604345705,-16318180760227671),(-13801266646558078,-12916323731298583),(-2719696793371279,-166894755279066),(-3516417794810288,-2152720621883098)]⟩
def f282 : AnnotatedLeaf := [⟨⟨28823968652797184,[0, 5, 1, 7, 4]⟩,.terminal⟩,⟨⟨25445199409464832,[5, 1, 3, 7, 4, 0]⟩,.terminal⟩,⟨⟨17788425975665920,[0, 5, 2, 1, 7, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t282 : CornerProof.Search := (.branch (0,1) (.branch (1,0) .done (.branch (0,0) .done .done)) .done)
def cuts : List Cut := [c26696,c28491,c28603,c28702,c32475,c33331,c243,c282]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f26696,t26696,c26696.box),(f28491,t28491,c28491.box),(f28603,t28603,c28603.box),(f28702,t28702,c28702.box),(f32475,t32475,c32475.box),(f33331,t33331,c33331.box),(f243,t243,c243.box),(f282,t282,c282.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check26696 : FifthStrict.CornerKernel.rawCheck f26696 t26696 c26696.box = true := check_of_batch batchCheckOK 0 rfl
theorem area26696 : StrictCut c26696 := physical c26696 f26696 t26696 check26696
theorem check28491 : FifthStrict.CornerKernel.rawCheck f28491 t28491 c28491.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28491 : StrictCut c28491 := physical c28491 f28491 t28491 check28491
theorem check28603 : FifthStrict.CornerKernel.rawCheck f28603 t28603 c28603.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28603 : StrictCut c28603 := physical c28603 f28603 t28603 check28603
theorem check28702 : FifthStrict.CornerKernel.rawCheck f28702 t28702 c28702.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28702 : StrictCut c28702 := physical c28702 f28702 t28702 check28702
theorem check32475 : FifthStrict.CornerKernel.rawCheck f32475 t32475 c32475.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32475 : StrictCut c32475 := physical c32475 f32475 t32475 check32475
theorem check33331 : FifthStrict.CornerKernel.rawCheck f33331 t33331 c33331.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33331 : StrictCut c33331 := physical c33331 f33331 t33331 check33331
theorem check243 : FifthStrict.CornerKernel.rawCheck f243 t243 c243.box = true := check_of_batch batchCheckOK 6 rfl
theorem area243 : StrictCut c243 := physical c243 f243 t243 check243
theorem check282 : FifthStrict.CornerKernel.rawCheck f282 t282 c282.box = true := check_of_batch batchCheckOK 7 rfl
theorem area282 : StrictCut c282 := physical c282 f282 t282 check282
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area26696
  · exact area28491
  · exact area28603
  · exact area28702
  · exact area32475
  · exact area33331
  · exact area243
  · exact area282
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0103
