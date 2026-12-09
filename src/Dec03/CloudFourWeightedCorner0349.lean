import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0349
def c27836 : Cut := ⟨27836,[(0,4716158501352293),(120262041784483484,141484755040568805),(17685594380071100,21222713256085320),(14958332363542030,16318180760227669),(4305441243766194,12471363044082795),(0,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(4305441243766194,6458161865649291)]⟩
def f27836 : AnnotatedLeaf := [⟨⟨31006697173860772,[9, 2, 3, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨15188151665016296,[0, 9, 8, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8311066475238476,[0, 9, 1, 11, 4, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17551678723812390,[0, 9, 8, 5, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩]
def t27836 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done .done))
def c28077 : Cut := ⟨28077,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f28077 : AnnotatedLeaf := [⟨⟨14572209331960393,[0, 6, 2, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨17431212045466248,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23914536855299148,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16139635805202145,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t28077 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) .done .done))
def c28135 : Cut := ⟨28135,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f28135 : AnnotatedLeaf := [⟨⟨16347773877350324,[0, 9, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31516500616453846,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7875617246320507,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16317702297803258,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t28135 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done .done) .done)
def c28144 : Cut := ⟨28144,[(56593902016227524,61310060517579817),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,3399620991714097),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f28144 : AnnotatedLeaf := [⟨⟨22682278066159097,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13974546569360032,[0, 9, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨10830685486873064,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24570083915535741,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28144 : CornerProof.Search := (.branch (0,3) .done (.branch (1,1) .done .done))
def c28238 : Cut := ⟨28238,[(61310060517579817,68384298269608258),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f28238 : AnnotatedLeaf := [⟨⟨2942604945857580,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨910988565881056,[0, 6, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25386113351144078,[0, 9, 6, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨42817887175045220,[0, 9, 6, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t28238 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done .done))
def c28299 : Cut := ⟨28299,[(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(219301370312881648,226375608064910089),(-10878787173485114,-9518938776799475),(0,1076360310941548),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(4305441243766194,8223692535184629)]⟩
def f28299 : AnnotatedLeaf := [⟨⟨5316149371060478,[0, 2, 1, 9, 5, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨8070649547252012,[0, 6, 2, 1, 9, 5, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25209711914830169,[0, 6, 2, 7, 1, 9, 3, 4, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 9 true) .terminal .terminal))⟩,⟨⟨33461083204785275,[0, 6, 2, 7, 12, 1, 5, 11]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t28299 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) .done .done))
def c28368 : Cut := ⟨28368,[(63668139768255964,66026219018932111),(346637649849393573,360786125353450453),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]⟩
def f28368 : AnnotatedLeaf := [⟨⟨8867906521146124,[0, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13828152199584756,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14616535849163201,[0, 9, 2, 7, 10, 1, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨34744999468033853,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t28368 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) .done .done))
def c28440 : Cut := ⟨28440,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-10225422953944712),(-5439393586742557,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f28440 : AnnotatedLeaf := [⟨⟨16046038538981618,[4, 9, 6, 2, 10, 1, 3, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨241706246445935,[2, 1, 11, 3, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨35462430022375783,[6, 2, 10, 1, 11, 8, 4, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20307419230124598,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t28440 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) .done .done))
def cuts : List Cut := [c27836,c28077,c28135,c28144,c28238,c28299,c28368,c28440]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27836,t27836,c27836.box),(f28077,t28077,c28077.box),(f28135,t28135,c28135.box),(f28144,t28144,c28144.box),(f28238,t28238,c28238.box),(f28299,t28299,c28299.box),(f28368,t28368,c28368.box),(f28440,t28440,c28440.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27836 : FifthStrict.CornerKernel.rawCheck f27836 t27836 c27836.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27836 : StrictCut c27836 := physical c27836 f27836 t27836 check27836
theorem check28077 : FifthStrict.CornerKernel.rawCheck f28077 t28077 c28077.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28077 : StrictCut c28077 := physical c28077 f28077 t28077 check28077
theorem check28135 : FifthStrict.CornerKernel.rawCheck f28135 t28135 c28135.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28135 : StrictCut c28135 := physical c28135 f28135 t28135 check28135
theorem check28144 : FifthStrict.CornerKernel.rawCheck f28144 t28144 c28144.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28144 : StrictCut c28144 := physical c28144 f28144 t28144 check28144
theorem check28238 : FifthStrict.CornerKernel.rawCheck f28238 t28238 c28238.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28238 : StrictCut c28238 := physical c28238 f28238 t28238 check28238
theorem check28299 : FifthStrict.CornerKernel.rawCheck f28299 t28299 c28299.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28299 : StrictCut c28299 := physical c28299 f28299 t28299 check28299
theorem check28368 : FifthStrict.CornerKernel.rawCheck f28368 t28368 c28368.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28368 : StrictCut c28368 := physical c28368 f28368 t28368 check28368
theorem check28440 : FifthStrict.CornerKernel.rawCheck f28440 t28440 c28440.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28440 : StrictCut c28440 := physical c28440 f28440 t28440 check28440
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27836
  · exact area28077
  · exact area28135
  · exact area28144
  · exact area28238
  · exact area28299
  · exact area28368
  · exact area28440
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0349
