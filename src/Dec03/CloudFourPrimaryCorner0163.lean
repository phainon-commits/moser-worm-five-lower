import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0163
def c17928 : Cut := ⟨17928,[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(679924198342819,1359848396685639),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f17928 : AnnotatedLeaf := [⟨⟨8803596270234112,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨42659572775132160,[6, 2, 7, 1, 3, 5, 0]⟩,.terminal⟩,⟨⟨15203363710046976,[0, 6, 2, 10, 11, 5]⟩,.terminal⟩,⟨⟨5391061282514688,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩]
def t17928 : CornerProof.Search := (.branch (2,0) (.branch (0,3) (.branch (1,3) .done (.branch (1,0) .done .done)) .done) .done)
def c22796 : Cut := ⟨22796,[(62489100142917890,63668139768255964),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6996342021120067),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f22796 : AnnotatedLeaf := [⟨⟨41385709138300928,[0, 6, 7, 3, 5]⟩,.terminal⟩,⟨⟨17048244764017920,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨7552477939959552,[5, 0, 6, 2, 10, 3]⟩,.terminal⟩,⟨⟨6071162195649536,[0, 2, 7, 3, 4]⟩,.terminal⟩]
def t22796 : CornerProof.Search := (.branch (0,0) (.branch (2,0) (.branch (2,3) .done (.branch (2,1) .done .done)) .done) .done)
def c25907 : Cut := ⟨25907,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-13598483966856393,-12238635570170754),(-10763603109415486,-10225422953944712),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]⟩
def f25907 : AnnotatedLeaf := [⟨⟨44879887735725056,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨20294852594860288,[6, 2, 7, 1, 8, 4, 0]⟩,.terminal⟩,⟨⟨1486925922672128,[2, 1, 11, 4, 0, 9, 6]⟩,.terminal⟩,⟨⟨5395927784670464,[4, 0, 9, 6, 2, 7, 1]⟩,.terminal⟩]
def t25907 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (2,3) (.branch (2,0) .done .done) .done)) .done)
def c27678 : Cut := ⟨27678,[(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,21222713256085320),(-21757574346970227,-19037877553598949),(4305441243766194,6458161865649291),(-20397725950284588,-19037877553598949),(4305441243766194,6458161865649291),(-10878787173485114,-2719696793371279),(-2152720621883098,0)]⟩
def f27678 : AnnotatedLeaf := [⟨⟨44178945997539072,[2, 1, 4, 7]⟩,.terminal⟩,⟨⟨12858946755041792,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨12166595655444480,[2, 5, 1, 4, 7]⟩,.terminal⟩,⟨⟨2853105629902592,[2, 8, 1, 4, 7]⟩,.terminal⟩]
def t27678 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) .done (.branch (0,1) (.branch (1,1) .done .done) .done)))
def c28255 : Cut := ⟨28255,[(63668139768255964,66026219018932111),(311266461089251372,313035020527258482),(3537118876014220,7074237752028440),(17678029156913308,18357953355256127),(-7534522176590841,-6458161865649292),(10198862975142293,10878787173485113),(-11839963420357035,-10763603109415486),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f28255 : AnnotatedLeaf := [⟨⟨28319454384053504,[3, 5, 12, 0, 9, 6, 7]⟩,.terminal⟩,⟨⟨22168913825529088,[0, 2, 7, 3, 5]⟩,.terminal⟩,⟨⟨17846611411895296,[5, 0, 6, 7, 10, 3]⟩,.terminal⟩,⟨⟨3722614416450048,[7, 10, 11, 5, 12, 0]⟩,.terminal⟩]
def t28255 : CornerProof.Search := (.branch (0,0) (.branch (2,3) .done (.branch (1,1) (.branch (1,0) .done .done) .done)) .done)
def c29553 : Cut := ⟨29553,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-3229080932824647,-1076360310941549),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]⟩
def f29553 : AnnotatedLeaf := [⟨⟨39796375561797376,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨11414849473308416,[4, 0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨11086272824032768,[0, 2, 7, 10, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨9760096178789376,[5, 0, 6, 2, 7, 10, 1]⟩,.terminal⟩]
def t29553 : CornerProof.Search := (.branch (2,0) (.branch (0,3) .done (.branch (0,0) .done (.branch (2,1) .done .done))) .done)
def c33840 : Cut := ⟨33840,[(69563337894946331,70742377520284405),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-4079545190056918,-3399620991714099),(-8610882487532389,-8072702332061615),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f33840 : AnnotatedLeaf := [⟨⟨9057601807179264,[6, 2, 10, 1, 3, 4, 5, 0]⟩,.terminal⟩,⟨⟨13969796006187520,[8, 5, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨39276129661764864,[6, 2, 10, 1, 11, 4, 5, 12, 0]⟩,.terminal⟩,⟨⟨9754066562796288,[6, 2, 10, 1, 11, 3, 5, 0]⟩,.terminal⟩]
def t33840 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (0,0) (.branch (2,3) .done .done) .done)) .done)
def c35975 : Cut := ⟨35975,[(62489100142917890,63668139768255964),(207805733965835432,208690013684838987),(4421398595017775,4863538454519552),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7479166181771014,7819128280942424),(-9149062643003164,-8879972565267777),(2379734694199868,2719696793371278),(-1883630544147711,-1614540466412324)]⟩
def f35975 : AnnotatedLeaf := [⟨⟨20417039234295040,[0, 8, 1, 3, 6, 12]⟩,.terminal⟩,⟨⟨2118352850386688,[1, 6, 12, 0, 9, 8]⟩,.terminal⟩,⟨⟨30298769019768320,[1, 6, 12, 0, 7, 8]⟩,.terminal⟩,⟨⟨19223432933477888,[12, 0, 2, 10, 3, 6]⟩,.terminal⟩]
def t35975 : CornerProof.Search := (.branch (2,1) (.branch (2,3) .done (.branch (0,3) (.branch (1,3) .done .done) .done)) .done)
def cuts : List Cut := [c17928,c22796,c25907,c27678,c28255,c29553,c33840,c35975]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17928,t17928,c17928.box),(f22796,t22796,c22796.box),(f25907,t25907,c25907.box),(f27678,t27678,c27678.box),(f28255,t28255,c28255.box),(f29553,t29553,c29553.box),(f33840,t33840,c33840.box),(f35975,t35975,c35975.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17928 : FifthStrict.CornerKernel.rawCheck f17928 t17928 c17928.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17928 : StrictCut c17928 := physical c17928 f17928 t17928 check17928
theorem check22796 : FifthStrict.CornerKernel.rawCheck f22796 t22796 c22796.box = true := check_of_batch batchCheckOK 1 rfl
theorem area22796 : StrictCut c22796 := physical c22796 f22796 t22796 check22796
theorem check25907 : FifthStrict.CornerKernel.rawCheck f25907 t25907 c25907.box = true := check_of_batch batchCheckOK 2 rfl
theorem area25907 : StrictCut c25907 := physical c25907 f25907 t25907 check25907
theorem check27678 : FifthStrict.CornerKernel.rawCheck f27678 t27678 c27678.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27678 : StrictCut c27678 := physical c27678 f27678 t27678 check27678
theorem check28255 : FifthStrict.CornerKernel.rawCheck f28255 t28255 c28255.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28255 : StrictCut c28255 := physical c28255 f28255 t28255 check28255
theorem check29553 : FifthStrict.CornerKernel.rawCheck f29553 t29553 c29553.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29553 : StrictCut c29553 := physical c29553 f29553 t29553 check29553
theorem check33840 : FifthStrict.CornerKernel.rawCheck f33840 t33840 c33840.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33840 : StrictCut c33840 := physical c33840 f33840 t33840 check33840
theorem check35975 : FifthStrict.CornerKernel.rawCheck f35975 t35975 c35975.box = true := check_of_batch batchCheckOK 7 rfl
theorem area35975 : StrictCut c35975 := physical c35975 f35975 t35975 check35975
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17928
  · exact area22796
  · exact area25907
  · exact area27678
  · exact area28255
  · exact area29553
  · exact area33840
  · exact area35975
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0163
