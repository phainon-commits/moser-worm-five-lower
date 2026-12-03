import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0124
def c735 : Cut := ⟨735,[(62489100142917890,63668139768255964),(212227132560853208,215764251436867428),(7074237752028440,7958517471031995),(17678029156913308,19037877553598947),(-7649010884878002,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f735 : AnnotatedLeaf := [⟨⟨30822306343901696,[1, 11, 4, 12, 0, 9, 2]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1482946668938496,[0, 2, 8, 3, 4]⟩,.terminal⟩,⟨⟨7611435580017664,[4, 0, 9, 2, 10, 11]⟩,.terminal⟩,⟨⟨12711474859277056,[0, 2, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8868682172616704,[6, 0, 9, 2, 8, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10352831376199680,[4, 0, 9, 7, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨207917036976640,[4, 0, 9, 2, 8, 10, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩]
def t735 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (2,1) .done .done)) .done)
theorem check735 : FifthStrict.CornerKernel.rawCheck f735 t735 c735.box = true := by decide +kernel
theorem area735 : StrictCut c735 := physical c735 f735 t735 check735
def c916 : Cut := ⟨916,[(61310060517579817,61899580330248853),(332489174345336692,336026293221350912),(0,3537118876014220),(-4079545190056918,-3739583090885509),(-2018175583015405,-1883630544147711),(-8159090380113836,-6799241983428197),(-3229080932824647,-2152720621883098),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f916 : AnnotatedLeaf := [⟨⟨16410804170463488,[3, 4, 12, 0, 6, 2, 10, 1]⟩,.terminal⟩,⟨⟨7524703473484288,[1, 3, 4, 0, 9, 2]⟩,(.rotate 1 .terminal)⟩,⟨⟨20992114251537408,[6, 2, 7, 1, 11, 3, 5, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨4147162093153792,[1, 8, 4, 0, 6, 2]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16585379166209280,[2, 1, 11, 3, 8, 5, 4, 12, 0]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨3934436146482432,[3, 4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨2462994736597248,[0, 9, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t916 : CornerProof.Search := (.branch (0,3) (.branch (0,1) (.branch (1,3) .done .done) .done) .done)
theorem check916 : FifthStrict.CornerKernel.rawCheck f916 t916 c916.box = true := by decide +kernel
theorem area916 : StrictCut c916 := physical c916 f916 t916 check916
def c945 : Cut := ⟨945,[(63668139768255964,64847179393594037),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-4843621399236970,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f945 : AnnotatedLeaf := [⟨⟨27825522905085184,[7, 10, 1, 11, 8, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 1 7 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17654902938397696,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3900699653812480,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6797917199389184,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2352686942455040,[7, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3809909758278912,[8, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨9715954640509440,[6, 2, 7, 10, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t945 : CornerProof.Search := (.branch (1,1) .done (.branch (2,3) .done (.branch (1,3) .done .done)))
theorem check945 : FifthStrict.CornerKernel.rawCheck f945 t945 c945.box = true := by decide +kernel
theorem area945 : StrictCut c945 := physical c945 f945 t945 check945
def c950 : Cut := ⟨950,[(63668139768255964,66026219018932111),(339121272237863355,339563412097365133),(3537118876014220,5305678314021330),(-8159090380113836,-6799241983428197),(-4843621399236970,-4305441243766195),(-10878787173485114,-9518938776799475),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-1076360310941549,-807270233206162)]⟩
def f950 : AnnotatedLeaf := [⟨⟨6428834609296640,[6, 2, 7, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5685197468001024,[8, 5, 4, 0, 6, 2, 1]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4990706090306304,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨13735214299685888,[5, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨7470228527235840,[6, 2, 7, 1, 8, 4, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12867554095928064,[6, 2, 7, 1, 3, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20879858947474176,[6, 2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩]
def t950 : CornerProof.Search := (.branch (2,1) (.branch (1,1) (.branch (1,3) .done .done) .done) .done)
theorem check950 : FifthStrict.CornerKernel.rawCheck f950 t950 c950.box = true := by decide +kernel
theorem area950 : StrictCut c950 := physical c950 f950 t950 check950
def c977 : Cut := ⟨977,[(59541501079572706,60131020892241743),(332489174345336692,334257733783343802),(3094979016512442,3316048946263331),(-6799241983428197,-6119317785085377),(-1076360310941549,0),(-10878787173485114,-9518938776799475),(-2152720621883098,-1076360310941549),(-3399620991714099,-2719696793371279),(0,538180155470774)]⟩
def f977 : AnnotatedLeaf := [⟨⟨22669585968871936,[12, 0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 0 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11242498381933312,[4, 12, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10973154433131264,[1, 5, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨11102026033395968,[0, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨4386519272749312,[4, 12, 0, 6, 2, 7, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨10185491462575104,[12, 0, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1498318485271040,[12, 0, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t977 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (0,1) .done .done)))
theorem check977 : FifthStrict.CornerKernel.rawCheck f977 t977 c977.box = true := by decide +kernel
theorem area977 : StrictCut c977 := physical c977 f977 t977 check977
def c1112 : Cut := ⟨1112,[(61310060517579817,63668139768255964),(337794852659358022,338679132378361577),(3537118876014220,3979258735515997),(0,1359848396685639),(-4305441243766195,-3229080932824647),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f1112 : AnnotatedLeaf := [⟨⟨24325935917039360,[9, 6, 2, 7, 10, 1, 11, 8, 4, 5, 12, 0]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6941525893402368,[12, 0, 9, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 2 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2969885349270528,[0, 2, 7, 1, 3, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨22402518622409984,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨11455564122807808,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨1799538062210816,[7, 1, 11, 3, 4, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2162626070787072,[6, 2, 10, 1, 11, 4, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t1112 : CornerProof.Search := (.branch (0,3) (.branch (2,3) (.branch (0,1) .done .done) .done) .done)
theorem check1112 : FifthStrict.CornerKernel.rawCheck f1112 t1112 c1112.box = true := by decide +kernel
theorem area1112 : StrictCut c1112 := physical c1112 f1112 t1112 check1112
def c1202 : Cut := ⟨1202,[(60720540704910780,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-6458161865649292,-4305441243766195),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f1202 : AnnotatedLeaf := [⟨⟨14126995080537856,[2, 7, 1, 4, 5, 0]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨14123879354577920,[2, 10, 1, 4, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3395014703765504,[10, 1, 3, 4, 12, 0, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27107940388057600,[12, 0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨9695577972106496,[1, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨1127621654461184,[4, 12, 0, 2, 7, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2480564884421376,[7, 1, 4, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩]
def t1202 : CornerProof.Search := (.branch (1,1) .done (.branch (0,3) .done (.branch (0,1) .done .done)))
theorem check1202 : FifthStrict.CornerKernel.rawCheck f1202 t1202 c1202.box = true := by decide +kernel
theorem area1202 : StrictCut c1202 := physical c1202 f1202 t1202 check1202
def c1242 : Cut := ⟨1242,[(62489100142917890,63668139768255964),(311266461089251372,314803579965265592),(2652839157010665,3537118876014220),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-12916323731298583,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f1242 : AnnotatedLeaf := [⟨⟨4051282513570048,[10, 1, 5, 12, 0, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18174706085921536,[4, 12, 0, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2676740663406848,[1, 5, 12, 0, 6, 2]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11052024385805824,[4, 12, 0, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨9155123092489472,[1, 5, 12, 0, 9, 6, 7]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14002174677380352,[4, 12, 0, 9, 2, 10, 3]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨12945542619353856,[5, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t1242 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (1,3) .done .done)))
theorem check1242 : FifthStrict.CornerKernel.rawCheck f1242 t1242 c1242.box = true := by decide +kernel
theorem area1242 : StrictCut c1242 := physical c1242 f1242 t1242 check1242
def cuts : List Cut := [c735,c916,c945,c950,c977,c1112,c1202,c1242]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area735
  · exact area916
  · exact area945
  · exact area950
  · exact area977
  · exact area1112
  · exact area1202
  · exact area1242
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0124
